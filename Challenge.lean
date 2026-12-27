module

@[expose] public section

/-!
# Concept satisfiability in the description logic ALCI_RCC5 is undecidable

This file is the statement to be audited. It contains all definitions and four theorems, whose proofs
are in `Solution.lean`. It imports nothing but Lean's core.

ALCI_RCC5 is the description logic ALCI whose roles are the five RCC5 relations between regions. The
question whether its concept satisfiability is decidable was asked by M. Wessel in 2002/2003.

* `enc_general`: the concept `enc bot M` is satisfiable if and only if the two-counter machine `M`
  runs forever.
* `enc_sets`: the same for models that consist of actual sets, with no composition table.
* `enc_finite`: the concept `enc top M` has a finite model if and only if `M` halts.
* `CM2.compile_correct`: the machines used here can simulate those of the literature.

**How undecidability follows.** `enc` and `CM2.compile` are explicit programs (ordinary Lean functions
on finite data; no axiom and no `noncomputable` enters their definition). So a decision procedure for
satisfiability, or for finite satisfiability, would decide the halting problem of two-counter
machines, which is undecidable (Minsky 1967; Dudenhefner 2022, Theorem 6, for exactly the machines in
Section 4). **Two steps are not formalized here:** the undecidability of that halting problem, which
is cited, and the statement that `enc` and `CM2.compile` are computable in the sense of recursion
theory, which is to be seen from their definitions.
-/

namespace ALCIRCC5

/-! ## 1. The logic -/

/-- The five RCC5 relations between two regions: equal, proper part, its converse (proper
superset), partial overlap, disjoint. -/
inductive Atom | eq | pp | ppi | po | dr
deriving DecidableEq

open Atom

/-- The converse of a relation. -/
def conv : Atom → Atom
  | eq => eq | pp => ppi | ppi => pp | po => po | dr => dr

/-- The RCC5 composition table: if `x` is related to `y` by `r` and `y` to `z` by `s`, then the
relation of `x` to `z` is one of those in the list `comp r s`. -/
def comp : Atom → Atom → List Atom
  | eq, b => [b]
  | a, eq => [a]
  | pp, pp => [pp]
  | pp, ppi => [eq, pp, ppi, po, dr]
  | pp, po => [pp, po, dr]
  | pp, dr => [dr]
  | ppi, pp => [eq, pp, ppi, po]
  | ppi, ppi => [ppi]
  | ppi, po => [ppi, po]
  | ppi, dr => [ppi, po, dr]
  | po, pp => [pp, po]
  | po, ppi => [ppi, po, dr]
  | po, po => [eq, pp, ppi, po, dr]
  | po, dr => [ppi, po, dr]
  | dr, pp => [pp, po, dr]
  | dr, ppi => [dr]
  | dr, po => [pp, po, dr]
  | dr, dr => [eq, pp, ppi, po, dr]

/-- The concepts of the description logic ALCI_RCC5, in negation normal form. `ex r c` is `∃r.c`
("some region related by `r` satisfies `c`") and `all r c` is `∀r.c`. Inverse roles are not needed:
the inverse of a relation is again one of the five. Concept names are natural numbers. -/
inductive Concept
  | top | bot
  | atom (a : Nat)
  | natom (a : Nat)
  | and (c d : Concept)
  | or (c d : Concept)
  | ex (r : Atom) (c : Concept)
  | all (r : Atom) (c : Concept)

/-- An interpretation: the regions are the elements of `α` with `dom`; `rho x y` is the one relation
in which `x` stands to `y`; `val a` is the set of regions with the name `a`. -/
structure Interp (α : Type) where
  dom : α → Prop
  rho : α → α → Atom
  val : Nat → α → Prop

/-- `sat I x c`: region `x` satisfies the concept `c`. -/
def sat {α : Type} (I : Interp α) : α → Concept → Prop
  | _, .top => True
  | _, .bot => False
  | x, .atom a => I.val a x
  | x, .natom a => ¬ I.val a x
  | x, .and c d => sat I x c ∧ sat I x d
  | x, .or c d => sat I x c ∨ sat I x d
  | x, .ex r c => ∃ y, I.dom y ∧ I.rho x y = r ∧ sat I y c
  | x, .all r c => ∀ y, I.dom y → I.rho x y = r → sat I y c

/-- The models of ALCI_RCC5: `eq` is the identity, the relations of `(x, y)` and `(y, x)` are
converse to each other, and every triangle respects the composition table. -/
structure RCC5Interp {α : Type} (I : Interp α) : Prop where
  refl_eq : ∀ x, I.dom x → I.rho x x = eq
  eq_id : ∀ x y, I.dom x → I.dom y → I.rho x y = eq → x = y
  conv_ : ∀ x y, I.dom x → I.dom y → I.rho y x = conv (I.rho x y)
  comp_ : ∀ x y z, I.dom x → I.dom y → I.dom z →
    I.rho x z ∈ comp (I.rho x y) (I.rho y z)

/-- Concept satisfiability: some region of some model satisfies the concept. (Models on types in
`Type` suffice, because the semantics is first-order and the language is countable.) -/
def Satisfiable (C0 : Concept) : Prop :=
  ∃ (α : Type), ∃ I : Interp α, RCC5Interp I ∧ ∃ x, I.dom x ∧ sat I x C0

/-- Finite satisfiability: the same with finitely many regions. -/
def FinSatisfiable (C0 : Concept) : Prop :=
  ∃ (α : Type) (I : Interp α), RCC5Interp I ∧
    (∃ l : List α, ∀ x, I.dom x → x ∈ l) ∧ ∃ x, I.dom x ∧ sat I x C0

open Classical in
/-- The relation between two sets, in the ordinary meaning of the words: equal, proper subset,
proper superset, disjoint, and otherwise overlapping. The composition table is not used. -/
noncomputable def setRel {α P : Type} (reg : α → P → Prop) : α → α → Atom :=
  fun x y =>
    if (∀ p, reg x p ↔ reg y p) then eq
    else if (∀ p, reg x p → reg y p) then pp
    else if (∀ p, reg y p → reg x p) then ppi
    else if (∀ p, ¬ (reg x p ∧ reg y p)) then dr
    else po

/-- Satisfiability by actual sets: the regions are non-empty, pairwise different sets of points
`reg y ⊆ P`, and their relations are those of `setRel`. -/
def SetSatisfiable (C0 : Concept) : Prop :=
  ∃ (α P : Type) (reg : α → P → Prop) (val : Nat → α → Prop) (x : α),
    (∀ y, ∃ p, reg y p) ∧
    (∀ y z, (∀ p, reg y p ↔ reg z p) → y = z) ∧
    sat ⟨fun _ => True, setRel reg, val⟩ x C0

/-! ## 2. Two-counter machines -/

/-- The instructions. The counters are `false` and `true`. `inc r q` adds one to counter `r` and goes
to instruction `q`. `dec r qz qn` goes to `qz` if counter `r` is zero; otherwise it subtracts one and
goes to `qn`. -/
inductive Instr
  | inc (r : Bool) (q : Nat)
  | dec (r : Bool) (qz qn : Nat)

/-- A configuration: the number of the current instruction and the values of the two counters. -/
structure Cfg where
  pc : Nat
  a : Nat
  b : Nat

/-- One step of the program `M`. Outside the program nothing changes any more. -/
def step (M : List Instr) (s : Cfg) : Cfg :=
  match M[s.pc]? with
  | none => s
  | some (.inc false q) => ⟨q, s.a + 1, s.b⟩
  | some (.inc true q) => ⟨q, s.a, s.b + 1⟩
  | some (.dec false qz qn) => if s.a = 0 then ⟨qz, s.a, s.b⟩ else ⟨qn, s.a - 1, s.b⟩
  | some (.dec true qz qn) => if s.b = 0 then ⟨qz, s.a, s.b⟩ else ⟨qn, s.a, s.b - 1⟩

/-- The configuration after `k` steps, started at instruction 0 with both counters zero. -/
def conf (M : List Instr) : Nat → Cfg
  | 0 => ⟨0, 0, 0⟩
  | k + 1 => step M (conf M k)

/-- `M` halts: at some time the instruction number is outside the program. -/
def Halts (M : List Instr) : Prop := ∃ k, M.length ≤ (conf M k).pc

/-! ## 3. The concept of a machine

There are three chains of regions `c 0 ⊂ c 1 ⊂ …`, numbered `a = 0, 1, 2`: one for each counter, and
a clock. (Neighbours in a chain overlap instead of being nested; regions further apart are nested.)
Chain regions are coloured with their number modulo 5. A configuration is a region that lies, in each
chain, at the border of one chain region: disjoint from the earlier ones and inside the later ones.
That position is the value of the counter. -/

/-- The name "region of chain `a` with colour `i`". -/
def aC (a i : Nat) : Nat := 40 * a + i
/-- The name "my position in chain `a` has colour `i`". -/
def aU (a i : Nat) : Nat := 40 * a + 10 + i
/-- The name "first region of chain `a`". -/
def aB (a : Nat) : Nat := 40 * a + 20
/-- The name "last region of chain `a`", if there is one. -/
def aT (a : Nat) : Nat := 40 * a + 30
/-- The name "the machine is at instruction `q`". -/
def aQ (q : Nat) : Nat := 200 + q

/-- The conjunction of `f 0, …, f (n - 1)`. -/
def allB : Nat → (Nat → Concept) → Concept
  | 0, _ => .top
  | n + 1, f => .and (allB n f) (f n)

/-- "If I have the name `p`, then `c`." -/
def imp (p : Nat) (c : Concept) : Concept := .or (.natom p) c

/-- "`c` holds here and at every other region." This can be said because any two different regions
stand in one of the four relations. -/
def ev (c : Concept) : Concept :=
  .and c (.and (.all dr c) (.and (.all po c) (.and (.all pp c) (.all ppi c))))

/-- The colours `i` and `j` are neighbours modulo 5. -/
def adj (i j : Nat) : Bool := j == (i + 1) % 5 || i == (j + 1) % 5

/-- A chain region of colour `i` has no other colour, is disjoint from no region of its chain,
overlaps only regions of neighbouring colours, and is the last one or overlaps one of the next
colour. -/
def chainAx (a i : Nat) : Concept :=
  imp (aC a i) (.and (allB 5 fun j => .all dr (.natom (aC a j)))
    (.and (allB 5 fun j => if j = i then .top else .natom (aC a j))
    (.and (allB 5 fun j => if adj i j then .top else .all po (.natom (aC a j)))
      (.or (.atom (aT a)) (.ex po (.atom (aC a ((i + 1) % 5))))))))

/-- The first region has colour 0, contains no region of its chain, and overlaps none of colour 4. -/
def botAx (a : Nat) : Concept :=
  imp (aB a) (.and (.atom (aC a 0))
    (.and (allB 5 fun j => .all ppi (.natom (aC a j))) (.all po (.natom (aC a 4)))))

/-- The last region has colour 0, is contained in no region of its chain, and overlaps none of
colour 1. -/
def topAx (a : Nat) : Concept :=
  imp (aT a) (.and (.atom (aC a 0))
    (.and (allB 5 fun j => .all pp (.natom (aC a j))) (.all po (.natom (aC a 1)))))

/-- A region whose position in chain `a` has colour `i` overlaps a chain region of colour `i` and none
of another colour, contains no chain region, and does not overlap the last one. -/
def posAx (a i : Nat) : Concept :=
  imp (aU a i) (.and (.ex po (.atom (aC a i)))
    (.and (allB 5 fun j => if j = i then .top else .all po (.natom (aC a j)))
    (.and (allB 5 fun j => .all ppi (.natom (aC a j))) (.all po (.natom (aT a))))))

/-- "The machine is at instruction `q`"; if `q` is outside the program `M`, the concept `h`. -/
def stC (h : Concept) (M : List Instr) (q : Nat) : Concept :=
  if q < M.length then .atom (aQ q) else h

/-- "I overlap a configuration at instruction `q` with the position colours `i`, `j`, `k`." -/
def next (h : Concept) (M : List Instr) (q i j k : Nat) : Concept :=
  .ex po (.and (stC h M q)
    (.and (.atom (aU 0 (i % 5))) (.and (.atom (aU 1 (j % 5))) (.atom (aU 2 (k % 5))))))

/-- What the instruction with number `q` demands of a configuration with the position colours `i`,
`j`, `k`. The colour after `i` is `i + 1`, the one before is `i + 4`, modulo 5. "The counter is zero"
is "I overlap the first region of its chain". The clock always advances. -/
def trans (h : Concept) (M : List Instr) (q i j k : Nat) : Concept :=
  match M[q]? with
  | none => .top
  | some (.inc false q') => next h M q' (i + 1) j (k + 1)
  | some (.inc true q') => next h M q' i (j + 1) (k + 1)
  | some (.dec false qz qn) =>
      .or (.and (.ex po (.atom (aB 0))) (next h M qz i j (k + 1))) (next h M qn (i + 4) j (k + 1))
  | some (.dec true qz qn) =>
      .or (.and (.ex po (.atom (aB 1))) (next h M qz i j (k + 1))) (next h M qn i (j + 4) (k + 1))

/-- The demands of instruction `q`, for all colours. -/
def stateAx (h : Concept) (M : List Instr) (q : Nat) : Concept :=
  allB 5 fun i => allB 5 fun j => allB 5 fun k =>
    imp (aQ q) (imp (aU 0 i) (imp (aU 1 j) (imp (aU 2 k) (trans h M q i j k))))

/-- Everything that has to hold at every region. -/
def axioms (h : Concept) (M : List Instr) : Concept :=
  .and (allB 3 fun a => .and (.and (botAx a) (topAx a))
      (allB 5 fun i => .and (chainAx a i) (posAx a i)))
    (allB M.length fun q => stateAx h M q)

/-- The start configuration: instruction 0, and position 0 in each chain. -/
def start (h : Concept) (M : List Instr) : Concept :=
  .and (stC h M 0) (allB 3 fun a => .and (.atom (aU a 0)) (.ex po (.atom (aB a))))

/-- The concept of the machine `M`. The concept `h` is what a halted configuration has to satisfy:
with `bot` the machine must not halt, with `top` it may, and the run then ends there. -/
def enc (h : Concept) (M : List Instr) : Concept := .and (start h M) (ev (axioms h M))

/-! ## 4. The machines of the literature

Dudenhefner (FSCD 2022, Definition 2 and Problem 5) uses slightly different two-counter machines, for
which the undecidability of halting is stated there as Theorem 6. They translate into those above. -/

namespace CM2

/-- `inc r` adds one to counter `r`; `dec r q` subtracts one from it and jumps to `q` if it is not
zero. In the other cases the next instruction follows. -/
inductive Op
  | inc (r : Bool)
  | dec (r : Bool) (target : Nat)

/-- One step. Outside the program nothing changes any more. -/
def tick (P : List Op) (x : Cfg) : Cfg :=
  match P[x.pc]? with
  | none => x
  | some (.inc false) => ⟨x.pc+1, x.a+1, x.b⟩
  | some (.inc true) => ⟨x.pc+1, x.a, x.b+1⟩
  | some (.dec false q) =>
    if x.a = 0 then ⟨x.pc+1,x.a,x.b⟩ else ⟨q,x.a-1,x.b⟩
  | some (.dec true q) =>
    if x.b = 0 then ⟨x.pc+1,x.a,x.b⟩ else ⟨q,x.a,x.b-1⟩

/-- The configuration after the given number of steps, started at an arbitrary `x`. -/
def run (P : List Op) (x : Cfg) : Nat → Cfg
  | 0 => x
  | k+1 => tick P (run P x k)

/-- `P`, started at `x`, leaves the program at some time. -/
def Terminates (P : List Op) (x : Cfg) : Prop := ∃ k, P.length ≤ (run P x k).pc

/-- The length of the prefix that loads the start values of the two counters. -/
def offset (x : Cfg) : Nat := x.a+x.b+2

/-- The instruction with number `i` of that prefix. Its last two add one and subtract it again,
which gives a jump. -/
def initOp (x : Cfg) (i : Nat) : Instr :=
  if i < x.a then .inc false (i+1)
  else if i < x.a+x.b then .inc true (i+1)
  else if i = x.a+x.b then .inc false (i+1)
  else .dec false (offset x + x.pc) (offset x + x.pc)

/-- An instruction of `P` in the new format, with all instruction numbers shifted by `d`. -/
def relocate (d i : Nat) : Op → Instr
  | .inc r => .inc r (d + (i+1))
  | .dec r q => .dec r (d + (i+1)) (d+q)

/-- The translation of a program together with its start configuration. -/
def compile (P : List Op) (x : Cfg) : List Instr :=
  ((List.range (offset x)).map (initOp x)) ++ P.mapIdx (relocate (offset x))

end CM2

/-! ## 5. The theorems -/

/-- **Theorem 1.** The concept `enc bot M` is satisfiable in ALCI_RCC5 if and only if the
two-counter machine `M` runs forever. -/
theorem enc_general (M : List Instr) : Satisfiable (enc .bot M) ↔ ¬ Halts M := by
  sorry

/-- **Theorem 1 for sets.** The same when the regions are required to be non-empty, pairwise different
sets and the five relations are read in their ordinary meaning. -/
theorem enc_sets (M : List Instr) : SetSatisfiable (enc .bot M) ↔ ¬ Halts M := by
  sorry

/-- **Theorem 2.** The concept `enc top M` has a finite model if and only if `M` halts. -/
theorem enc_finite (M : List Instr) : FinSatisfiable (enc .top M) ↔ Halts M := by
  sorry

/-- **The link to the literature.** The program `P`, started at the configuration `x`, terminates if
and only if its translation halts, started at instruction 0 with empty counters. -/
theorem CM2.compile_correct (P : List CM2.Op) (x : Cfg) :
    Halts (CM2.compile P x) ↔ CM2.Terminates P x := by
  sorry

end ALCIRCC5
