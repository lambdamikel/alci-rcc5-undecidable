module

public import ALCIRCC5.Definitions

@[expose] public section

/-!
# Models and sets

A model of RCC5 is the same thing as a strict partial order ("proper part") together with a symmetric
relation ("disjoint") that is inherited by parts and never holds between a region and itself or one of
its parts. Every such structure is realized by non-empty sets, so `Satisfiable` and `SetSatisfiable` agree (`satisfiable_iff_set`).
-/

namespace ALCIRCC5

open Atom

/-- An RCC5 frame on a whole type: the conditions of `RCC5Interp` without a domain. -/
structure Frame {V : Type} (N : V → V → Atom) : Prop where
  refl_eq : ∀ x, N x x = eq
  eq_id : ∀ x y, N x y = eq → x = y
  conv_ : ∀ x y, N y x = conv (N x y)
  comp_ : ∀ x y z, N x z ∈ comp (N x y) (N y z)

/-- A frame with any valuation is an `RCC5Interp` with full domain. -/
theorem frame_rcc5 {V : Type} (N : V → V → Atom) (h : Frame N)
    (val : Nat → V → Prop) :
    RCC5Interp ⟨fun _ => True, N, val⟩ where
  refl_eq := fun x _ => h.refl_eq x
  eq_id := fun x y _ _ hxy => h.eq_id x y hxy
  conv_ := fun x y _ _ => h.conv_ x y
  comp_ := fun x y z _ _ _ => h.comp_ x y z

/-- An ordered-disjoint structure: a strict partial order plus a symmetric,
    irreflexive disjointness that is inherited by parts and excludes comparability. -/
structure ODStruct (N : Type) where
  lt : N → N → Prop
  disj : N → N → Prop
  ltIrr : ∀ x, ¬ lt x x
  ltTr : ∀ x y z, lt x y → lt y z → lt x z
  djSym : ∀ x y, disj x y → disj y x
  djIrr : ∀ x, ¬ disj x x
  ltNotDj : ∀ x y, lt x y → ¬ disj x y
  djDown : ∀ x y x' y', disj x y → (x' = x ∨ lt x' x) → (y' = y ∨ lt y' y) →
    disj x' y'

variable {N : Type}

theorem ODStruct.lt_ne (O : ODStruct N) {x y : N} (h : O.lt x y) : x ≠ y := by
  intro hxy; subst hxy; exact O.ltIrr x h

theorem ODStruct.lt_asymm (O : ODStruct N) {x y : N} (h : O.lt x y) :
    ¬ O.lt y x := fun h2 => O.ltIrr x (O.ltTr x y x h h2)

theorem ODStruct.dj_ne (O : ODStruct N) {x y : N} (h : O.disj x y) : x ≠ y := by
  intro hxy; subst hxy; exact O.djIrr x h

open Classical in
/-- The induced net: `EQ` on the diagonal, `PP`/`PPI` on comparable pairs, `DR`
    on disjoint ones, `PO` on the rest. -/
noncomputable def odNet (O : ODStruct N) : N → N → Atom :=
  fun x y => if x = y then eq else if O.lt x y then pp
    else if O.lt y x then ppi else if O.disj x y then dr else po

open Classical in
theorem odNet_self (O : ODStruct N) (x : N) : odNet O x x = eq := by
  show (if x = x then eq else _) = eq
  rw [ite_eq_left rfl]

open Classical in
theorem odNet_lt (O : ODStruct N) {x y : N} (h : O.lt x y) : odNet O x y = pp := by
  show (if x = y then eq else if O.lt x y then pp else _) = pp
  rw [ite_eq_right (O.lt_ne h), ite_eq_left h]

open Classical in
theorem odNet_gt (O : ODStruct N) {x y : N} (h : O.lt y x) : odNet O x y = ppi := by
  show (if x = y then eq else if O.lt x y then pp
    else if O.lt y x then ppi else _) = ppi
  rw [ite_eq_right (fun hxy => O.lt_ne h hxy.symm), ite_eq_right (O.lt_asymm h), ite_eq_left h]

open Classical in
theorem odNet_dj (O : ODStruct N) {x y : N} (h : O.disj x y) : odNet O x y = dr := by
  show (if x = y then eq else if O.lt x y then pp
    else if O.lt y x then ppi else if O.disj x y then dr else po) = dr
  rw [ite_eq_right (O.dj_ne h), ite_eq_right (fun hl => O.ltNotDj x y hl h),
    ite_eq_right (fun hl => O.ltNotDj y x hl (O.djSym x y h)), ite_eq_left h]

open Classical in
theorem odNet_po (O : ODStruct N) {x y : N} (h1 : x ≠ y) (h2 : ¬ O.lt x y)
    (h3 : ¬ O.lt y x) (h4 : ¬ O.disj x y) : odNet O x y = po := by
  show (if x = y then eq else if O.lt x y then pp
    else if O.lt y x then ppi else if O.disj x y then dr else po) = po
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

open Classical in
theorem odNet_cases (O : ODStruct N) (x y : N) :
    odNet O x y = eq ∨ odNet O x y = pp ∨ odNet O x y = ppi ∨
    odNet O x y = dr ∨ odNet O x y = po := by
  by_cases h1 : x = y
  · exact Or.inl (by rw [h1]; exact odNet_self O y)
  · by_cases h2 : O.lt x y
    · exact Or.inr (Or.inl (odNet_lt O h2))
    · by_cases h3 : O.lt y x
      · exact Or.inr (Or.inr (Or.inl (odNet_gt O h3)))
      · by_cases h4 : O.disj x y
        · exact Or.inr (Or.inr (Or.inr (Or.inl (odNet_dj O h4))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (odNet_po O h1 h2 h3 h4))))

open Classical in
theorem odNet_eq_inv (O : ODStruct N) {x y : N} (h : odNet O x y = eq) : x = y := by
  by_cases hxy : x = y
  · exact hxy
  · exfalso
    by_cases h2 : O.lt x y
    · rw [odNet_lt O h2] at h; exact absurd h (by decide)
    · by_cases h3 : O.lt y x
      · rw [odNet_gt O h3] at h; exact absurd h (by decide)
      · by_cases h4 : O.disj x y
        · rw [odNet_dj O h4] at h; exact absurd h (by decide)
        · rw [odNet_po O hxy h2 h3 h4] at h; exact absurd h (by decide)

open Classical in
theorem odNet_pp_inv (O : ODStruct N) {x y : N} (h : odNet O x y = pp) :
    O.lt x y := by
  by_cases h2 : O.lt x y
  · exact h2
  · exfalso
    by_cases hxy : x = y
    · subst hxy; rw [odNet_self] at h; exact absurd h (by decide)
    · by_cases h3 : O.lt y x
      · rw [odNet_gt O h3] at h; exact absurd h (by decide)
      · by_cases h4 : O.disj x y
        · rw [odNet_dj O h4] at h; exact absurd h (by decide)
        · rw [odNet_po O hxy h2 h3 h4] at h; exact absurd h (by decide)

open Classical in
theorem odNet_ppi_inv (O : ODStruct N) {x y : N} (h : odNet O x y = ppi) :
    O.lt y x := by
  by_cases h3 : O.lt y x
  · exact h3
  · exfalso
    by_cases hxy : x = y
    · subst hxy; rw [odNet_self] at h; exact absurd h (by decide)
    · by_cases h2 : O.lt x y
      · rw [odNet_lt O h2] at h; exact absurd h (by decide)
      · by_cases h4 : O.disj x y
        · rw [odNet_dj O h4] at h; exact absurd h (by decide)
        · rw [odNet_po O hxy h2 h3 h4] at h; exact absurd h (by decide)

open Classical in
theorem odNet_dr_inv (O : ODStruct N) {x y : N} (h : odNet O x y = dr) :
    O.disj x y := by
  by_cases h4 : O.disj x y
  · exact h4
  · exfalso
    by_cases hxy : x = y
    · subst hxy; rw [odNet_self] at h; exact absurd h (by decide)
    · by_cases h2 : O.lt x y
      · rw [odNet_lt O h2] at h; exact absurd h (by decide)
      · by_cases h3 : O.lt y x
        · rw [odNet_gt O h3] at h; exact absurd h (by decide)
        · rw [odNet_po O hxy h2 h3 h4] at h; exact absurd h (by decide)

open Classical in
/-- Every ordered-disjoint structure induces an RCC5 frame. Of the sixteen cases of two relations
    other than `eq`, four are forced: `pp;pp` and `ppi;ppi` by `ltTr`, `pp;dr` and `dr;ppi` by
    `djDown`. The rest exclude at most a few relations each, by the inversion lemmas. -/
theorem odNet_frame (O : ODStruct N) : Frame (odNet O) where
  refl_eq := odNet_self O
  eq_id := fun x y h => odNet_eq_inv O h
  conv_ := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; rw [odNet_self]; rfl
    · by_cases h2 : O.lt x y
      · rw [odNet_lt O h2, odNet_gt O h2]; rfl
      · by_cases h3 : O.lt y x
        · rw [odNet_gt O h3, odNet_lt O h3]; rfl
        · by_cases h4 : O.disj x y
          · rw [odNet_dj O h4, odNet_dj O (O.djSym x y h4)]; rfl
          · rw [odNet_po O hxy h2 h3 h4,
              odNet_po O (fun h => hxy h.symm) h3 h2 (fun h => h4 (O.djSym y x h))]
            rfl
  comp_ := by
    intro x y z
    by_cases hxy : x = y
    · subst hxy; rw [odNet_self]; simp [comp]
    by_cases hyz : y = z
    · subst hyz; rw [odNet_self O y]; cases h : odNet O x y <;> simp [comp]
    by_cases h1 : O.lt x y
    · by_cases h2 : O.lt y z
      · -- PP;PP forced by transitivity
        rw [odNet_lt O h1, odNet_lt O h2, odNet_lt O (O.ltTr x y z h1 h2)]; decide
      · by_cases h3 : O.lt z y
        · -- PP;PPI absorbed
          rw [odNet_lt O h1, odNet_gt O h3]
          rcases odNet_cases O x z with h|h|h|h|h <;> rw [h] <;> decide
        · by_cases h4 : O.disj y z
          · -- PP;DR forced by downward closure
            rw [odNet_lt O h1, odNet_dj O h4,
              odNet_dj O (O.djDown y z x z h4 (Or.inr h1) (Or.inl rfl))]; decide
          · -- PP;PO : exclude EQ and PPI
            rw [odNet_lt O h1, odNet_po O hyz h2 h3 h4]
            rcases odNet_cases O x z with h|h|h|h|h
            · exfalso; have e : x = z := odNet_eq_inv O h; subst e; exact h3 h1
            · rw [h]; decide
            · exact absurd (O.ltTr z x y (odNet_ppi_inv O h) h1) h3
            · rw [h]; decide
            · rw [h]; decide
    · by_cases h1' : O.lt y x
      · by_cases h2 : O.lt y z
        · -- PPI;PP : exclude DR (both sides above y)
          rw [odNet_gt O h1', odNet_lt O h2]
          rcases odNet_cases O x z with h|h|h|h|h
          · rw [h]; decide
          · rw [h]; decide
          · rw [h]; decide
          · exact absurd (O.djDown x z y y (odNet_dr_inv O h) (Or.inr h1') (Or.inr h2))
              (O.djIrr y)
          · rw [h]; decide
        · by_cases h3 : O.lt z y
          · -- PPI;PPI forced by transitivity
            rw [odNet_gt O h1', odNet_gt O h3, odNet_gt O (O.ltTr z y x h3 h1')]; decide
          · by_cases h4 : O.disj y z
            · -- PPI;DR : exclude EQ and PP
              rw [odNet_gt O h1', odNet_dj O h4]
              rcases odNet_cases O x z with h|h|h|h|h
              · exfalso; have e : x = z := odNet_eq_inv O h; subst e
                exact O.ltNotDj y x h1' h4
              · exact absurd (O.ltTr y x z h1' (odNet_pp_inv O h))
                  (fun hc => O.ltNotDj y z hc h4)
              · rw [h]; decide
              · rw [h]; decide
              · rw [h]; decide
            · -- PPI;PO : exclude EQ, PP, DR
              rw [odNet_gt O h1', odNet_po O hyz h2 h3 h4]
              rcases odNet_cases O x z with h|h|h|h|h
              · exfalso; have e : x = z := odNet_eq_inv O h; subst e; exact h2 h1'
              · exact absurd (O.ltTr y x z h1' (odNet_pp_inv O h)) h2
              · rw [h]; decide
              · exact absurd (O.djDown x z y z (odNet_dr_inv O h)
                  (Or.inr h1') (Or.inl rfl)) h4
              · rw [h]; decide
      · by_cases hd1 : O.disj x y
        · by_cases h2 : O.lt y z
          · -- DR;PP : exclude EQ and PPI
            rw [odNet_dj O hd1, odNet_lt O h2]
            rcases odNet_cases O x z with h|h|h|h|h
            · exfalso; have e : x = z := odNet_eq_inv O h; subst e
              exact O.ltNotDj y x h2 (O.djSym x y hd1)
            · rw [h]; decide
            · exact absurd (O.ltTr y z x h2 (odNet_ppi_inv O h))
                (fun hc => O.ltNotDj y x hc (O.djSym x y hd1))
            · rw [h]; decide
            · rw [h]; decide
          · by_cases h3 : O.lt z y
            · -- DR;PPI forced by downward closure
              rw [odNet_dj O hd1, odNet_gt O h3,
                odNet_dj O (O.djDown x y x z hd1 (Or.inl rfl) (Or.inr h3))]; decide
            · by_cases h4 : O.disj y z
              · -- DR;DR absorbed
                rw [odNet_dj O hd1, odNet_dj O h4]
                rcases odNet_cases O x z with h|h|h|h|h <;> rw [h] <;> decide
              · -- DR;PO : exclude EQ and PPI
                rw [odNet_dj O hd1, odNet_po O hyz h2 h3 h4]
                rcases odNet_cases O x z with h|h|h|h|h
                · exfalso; have e : x = z := odNet_eq_inv O h; subst e
                  exact h4 (O.djSym x y hd1)
                · rw [h]; decide
                · exact absurd (O.djSym z y (O.djDown x y z y hd1
                    (Or.inr (odNet_ppi_inv O h)) (Or.inl rfl))) h4
                · rw [h]; decide
                · rw [h]; decide
        · by_cases h2 : O.lt y z
          · -- PO;PP : exclude EQ, PPI, DR
            rw [odNet_po O hxy h1 h1' hd1, odNet_lt O h2]
            rcases odNet_cases O x z with h|h|h|h|h
            · exfalso; have e : x = z := odNet_eq_inv O h; subst e; exact h1' h2
            · rw [h]; decide
            · exact absurd (O.ltTr y z x h2 (odNet_ppi_inv O h)) h1'
            · exact absurd (O.djDown x z x y (odNet_dr_inv O h)
                (Or.inl rfl) (Or.inr h2)) hd1
            · rw [h]; decide
          · by_cases h3 : O.lt z y
            · -- PO;PPI : exclude EQ and PP
              rw [odNet_po O hxy h1 h1' hd1, odNet_gt O h3]
              rcases odNet_cases O x z with h|h|h|h|h
              · exfalso; have e : x = z := odNet_eq_inv O h; subst e; exact h1 h3
              · exact absurd (O.ltTr x z y (odNet_pp_inv O h) h3) h1
              · rw [h]; decide
              · rw [h]; decide
              · rw [h]; decide
            · by_cases h4 : O.disj y z
              · -- PO;DR : exclude EQ and PP
                rw [odNet_po O hxy h1 h1' hd1, odNet_dj O h4]
                rcases odNet_cases O x z with h|h|h|h|h
                · exfalso; have e : x = z := odNet_eq_inv O h; subst e
                  exact hd1 (O.djSym y x h4)
                · exact absurd (O.djSym y x (O.djDown y z y x h4 (Or.inl rfl)
                    (Or.inr (odNet_pp_inv O h)))) hd1
                · rw [h]; decide
                · rw [h]; decide
                · rw [h]; decide
              · -- PO;PO absorbed
                rw [odNet_po O hxy h1 h1' hd1, odNet_po O hyz h2 h3 h4]
                rcases odNet_cases O x z with h|h|h|h|h <;> rw [h] <;> decide

section
variable {α : Type} {I : Interp α}

/-- If every relation in `comp r1 r2` is `v`, then a path with the relations `r1`, `r2` forces the
    relation `v` between its ends. -/
theorem rho_forced (hI : RCC5Interp I) {x y z : α} (hx : I.dom x) (hy : I.dom y)
    (hz : I.dom z) {r1 r2 v : Atom} (h1 : I.rho x z = r1) (h2 : I.rho z y = r2)
    (hc : ∀ w ∈ comp r1 r2, w = v) : I.rho x y = v := by
  have hm := hI.comp_ x z y hx hz hy
  rw [h1, h2] at hm
  exact hc _ hm

/-- The ordered-disjoint structure of a model: its regions, with "proper part" and "disjoint". -/
noncomputable def odOfModel (hI : RCC5Interp I) : ODStruct {x : α // I.dom x} where
  lt := fun x y => I.rho x.val y.val = pp
  disj := fun x y => I.rho x.val y.val = dr
  ltIrr := by
    intro x h
    rw [hI.refl_eq x.val x.2] at h
    exact absurd h (by decide)
  ltTr := by
    intro x y z h1 h2
    exact rho_forced hI x.2 z.2 y.2 h1 h2 (by decide)
  djSym := by
    intro x y h
    rw [hI.conv_ x.val y.val x.2 y.2, h]; rfl
  djIrr := by
    intro x h
    rw [hI.refl_eq x.val x.2] at h
    exact absurd h (by decide)
  ltNotDj := by
    intro x y h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  djDown := by
    intro x y x' y' hxy hx' hy'
    -- first push the LEFT endpoint down: comp(PP,DR) = {DR}
    have hx'y : I.rho x'.val y.val = dr := by
      rcases hx' with rfl | hlt
      · exact hxy
      · exact rho_forced hI x'.2 y.2 x.2 hlt hxy (by decide)
    -- then the RIGHT one: comp(DR,PPI) = {DR}
    rcases hy' with rfl | hlt
    · exact hx'y
    · have hyy' : I.rho y.val y'.val = ppi := by
        rw [hI.conv_ y'.val y.val y'.2 y.2, hlt]; rfl
      exact rho_forced hI x'.2 y'.2 y.2 hx'y hyy' (by decide)

end

def ODStruct.le (O : ODStruct N) (x y : N) : Prop := x = y ∨ O.lt x y

theorem ODStruct.le_refl (O : ODStruct N) (x : N) : O.le x x := Or.inl rfl

theorem ODStruct.le_trans (O : ODStruct N) {x y z : N}
    (h1 : O.le x y) (h2 : O.le y z) : O.le x z := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (O.ltTr _ _ _ h1 h2)

theorem ODStruct.le_antisymm (O : ODStruct N) {x y : N}
    (h1 : O.le x y) (h2 : O.le y x) : x = y := by
  rcases h1 with rfl | h1
  · rfl
  · rcases h2 with rfl | h2
    · rfl
    · exact absurd (O.ltTr _ _ _ h1 h2) (O.ltIrr x)

/-- **THE REGION OF `x`**: the non-disjoint pairs with a coordinate `≤ x`.
    The set of all parts of `x` would not do: it loses `PO`. -/
def ODStruct.eta (O : ODStruct N) (x : N) : N × N → Prop :=
  fun p => ¬ O.disj p.1 p.2 ∧ (O.le p.1 x ∨ O.le p.2 x)

theorem ODStruct.eta_self (O : ODStruct N) (x : N) : O.eta x (x, x) :=
  ⟨O.djIrr x, Or.inl (O.le_refl x)⟩

theorem ODStruct.eta_sub_iff (O : ODStruct N) (x y : N) :
    (∀ p, O.eta x p → O.eta y p) ↔ O.le x y := by
  constructor
  · intro hsub
    rcases (hsub (x, x) (O.eta_self x)).2 with h | h <;> exact h
  · intro hle p hp
    exact ⟨hp.1, hp.2.imp (fun h => O.le_trans h hle) (fun h => O.le_trans h hle)⟩

theorem ODStruct.eta_inj (O : ODStruct N) {x y : N}
    (h : ∀ p, O.eta x p ↔ O.eta y p) : x = y :=
  O.le_antisymm ((O.eta_sub_iff x y).mp (fun p hp => (h p).mp hp))
    ((O.eta_sub_iff y x).mp (fun p hp => (h p).mpr hp))

theorem ODStruct.eta_disj_iff (O : ODStruct N) (x y : N) :
    O.disj x y ↔ ∀ p, ¬ (O.eta x p ∧ O.eta y p) := by
  constructor
  · rintro hxy p ⟨⟨hnd, hx⟩, ⟨-, hy⟩⟩
    rcases hx with hux | hvx
    · rcases hy with huy | hvy
      · exact O.djIrr p.1 (O.djDown x y p.1 p.1 hxy hux huy)
      · exact hnd (O.djDown x y p.1 p.2 hxy hux hvy)
    · rcases hy with huy | hvy
      · exact hnd (O.djSym _ _ (O.djDown x y p.2 p.1 hxy hvx huy))
      · exact O.djIrr p.2 (O.djDown x y p.2 p.2 hxy hvx hvy)
  · intro h
    exact Classical.byContradiction (fun hnd =>
      h (x, y) ⟨⟨hnd, Or.inl (O.le_refl x)⟩, ⟨hnd, Or.inr (O.le_refl y)⟩⟩)

/-- The ordered-disjoint structure carried by a family of nonempty sets. -/
def setOD {α P : Type} (reg : α → P → Prop) (hne : ∀ x, ∃ p, reg x p) :
    ODStruct α where
  lt := fun x y => (∀ p, reg x p → reg y p) ∧ ¬ (∀ p, reg y p → reg x p)
  disj := fun x y => ∀ p, ¬ (reg x p ∧ reg y p)
  ltIrr := fun _ h => h.2 (fun _ hp => hp)
  ltTr := fun _ _ _ h1 h2 =>
    ⟨fun p hp => h2.1 p (h1.1 p hp),
     fun hzx => h1.2 (fun p hp => hzx p (h2.1 p hp))⟩
  djSym := fun _ _ h p hp => h p ⟨hp.2, hp.1⟩
  djIrr := fun x h => by
    obtain ⟨p, hp⟩ := hne x
    exact h p ⟨hp, hp⟩
  ltNotDj := fun x y h hd => by
    obtain ⟨p, hp⟩ := hne x
    exact hd p ⟨hp, h.1 p hp⟩
  djDown := by
    rintro x y x' y' hxy hx' hy' p ⟨hp1, hp2⟩
    refine hxy p ⟨?_, ?_⟩
    · rcases hx' with rfl | h; · exact hp1
      exact h.1 p hp1
    · rcases hy' with rfl | h; · exact hp2
      exact h.1 p hp2

/-- The relation of sets is the one induced by their inclusions and disjointness. So the composition
    table holds for sets: this is proved, not assumed. -/
theorem setRel_odNet {α P : Type} (reg : α → P → Prop) (hne : ∀ x, ∃ p, reg x p)
    (hinj : ∀ x y, (∀ p, reg x p ↔ reg y p) → x = y) (x y : α) :
    setRel reg x y = odNet (setOD reg hne) x y := by
  classical
  by_cases hxy : ∀ p, reg x p ↔ reg y p
  · have hxy' : x = y := hinj x y hxy
    subst hxy'
    rw [odNet_self]
    show (if (∀ p, reg x p ↔ reg x p) then eq else _) = eq
    rw [ite_eq_left (fun _ => Iff.rfl)]
  · have hne' : x ≠ y := fun h => hxy (by rw [h]; exact fun _ => Iff.rfl)
    show (if (∀ p, reg x p ↔ reg y p) then eq else _) = _
    rw [ite_eq_right hxy]
    by_cases hs : ∀ p, reg x p → reg y p
    · have hlt : (setOD reg hne).lt x y :=
        ⟨hs, fun hr => hxy (fun p => ⟨hs p, hr p⟩)⟩
      rw [ite_eq_left hs, odNet_lt _ hlt]
    · rw [ite_eq_right hs]
      by_cases hr : ∀ p, reg y p → reg x p
      · have hlt : (setOD reg hne).lt y x :=
          ⟨hr, fun hs' => hxy (fun p => ⟨hs' p, hr p⟩)⟩
        rw [ite_eq_left hr, odNet_gt _ hlt]
      · rw [ite_eq_right hr]
        by_cases hd : ∀ p, ¬ (reg x p ∧ reg y p)
        · rw [ite_eq_left hd, odNet_dj _ hd]
        · rw [ite_eq_right hd]
          exact (odNet_po (setOD reg hne) hne'
            (fun h => hs h.1) (fun h => hr h.1) hd).symm

/-- A family of sets that satisfies the concept is a model of RCC5. -/
theorem setSat_sound {C0 : Concept} (h : SetSatisfiable C0) : Satisfiable C0 := by
  obtain ⟨α, P, reg, val, x, hne, hinj, hsat⟩ := h
  have hEq : setRel reg = odNet (setOD reg hne) :=
    funext (fun a => funext (fun b => setRel_odNet reg hne hinj a b))
  refine ⟨α, ⟨fun _ => True, setRel reg, val⟩, ?_, x, trivial, hsat⟩
  rw [show (⟨fun _ => True, setRel reg, val⟩ : Interp α)
        = ⟨fun _ => True, odNet (setOD reg hne), val⟩ by rw [hEq]]
  exact frame_rcc5 _ (odNet_frame _) val

/-- Every ordered-disjoint structure is realized by the sets `eta x`, with the same relations. -/
theorem odNet_setSat {C0 : Concept} (O : ODStruct N) (val : Nat → N → Prop)
    (x : N) (hsat : sat ⟨fun _ => True, odNet O, val⟩ x C0) :
    SetSatisfiable C0 := by
  refine ⟨N, N × N, O.eta, val, x, fun y => ⟨(y, y), O.eta_self y⟩,
    fun y z h => O.eta_inj h, ?_⟩
  have hEq : setRel O.eta = odNet O := by
    refine funext (fun a => funext (fun b => ?_))
    rw [setRel_odNet O.eta (fun y => ⟨(y, y), O.eta_self y⟩)
      (fun y z h => O.eta_inj h) a b]
    have hlt : ∀ u v : N, (setOD O.eta (fun y => ⟨(y, y), O.eta_self y⟩)).lt u v
        ↔ O.lt u v := by
      intro u v
      constructor
      · rintro ⟨h1, h2⟩
        rcases (O.eta_sub_iff u v).mp h1 with rfl | h
        · exact absurd (fun p hp => hp) h2
        · exact h
      · intro h
        exact ⟨(O.eta_sub_iff u v).mpr (Or.inr h),
          fun hr => absurd ((O.eta_sub_iff v u).mp hr) (fun hle =>
            (O.ltIrr u) (by rcases hle with rfl | h2; · exact h
                            exact O.ltTr _ _ _ h h2))⟩
    have hdj : ∀ u v : N, (setOD O.eta (fun y => ⟨(y, y), O.eta_self y⟩)).disj u v
        ↔ O.disj u v := fun u v => (O.eta_disj_iff u v).symm
    classical
    show odNet (setOD O.eta _) a b = odNet O a b
    unfold odNet
    by_cases h1 : a = b
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : O.lt a b
      · rw [ite_eq_left ((hlt a b).mpr h2), ite_eq_left h2]
      · rw [ite_eq_right (fun h => h2 ((hlt a b).mp h)), ite_eq_right h2]
        by_cases h3 : O.lt b a
        · rw [ite_eq_left ((hlt b a).mpr h3), ite_eq_left h3]
        · rw [ite_eq_right (fun h => h3 ((hlt b a).mp h)), ite_eq_right h3]
          by_cases h4 : O.disj a b
          · rw [ite_eq_left ((hdj a b).mpr h4), ite_eq_left h4]
          · rw [ite_eq_right (fun h => h4 ((hdj a b).mp h)), ite_eq_right h4]
  rw [show (⟨fun _ => True, setRel O.eta, val⟩ : Interp N)
        = ⟨fun _ => True, odNet O, val⟩ by rw [hEq]]
  exact hsat

/-- The read-off frame IS the model's relation — on every pair, not only the
    ones `odOfModel_pp` covers. -/
theorem odNet_odOfModel {α : Type} {I : Interp α} (hI : RCC5Interp I)
    (x y : {v : α // I.dom v}) :
    odNet (odOfModel hI) x y = I.rho x.val y.val := by
  classical
  cases hr : I.rho x.val y.val with
  | eq =>
      have hv : x.val = y.val := hI.eq_id _ _ x.2 y.2 hr
      have hxy : x = y := Subtype.ext hv
      rw [hxy, odNet_self]
  | pp => exact odNet_lt (odOfModel hI) hr
  | ppi =>
      refine odNet_gt (odOfModel hI) ?_
      show I.rho y.val x.val = pp
      rw [hI.conv_ x.val y.val x.2 y.2, hr]; rfl
  | dr => exact odNet_dj (odOfModel hI) hr
  | po =>
      refine odNet_po (odOfModel hI) ?_ ?_ ?_ ?_
      · intro hxy
        rw [hxy, hI.refl_eq y.val y.2] at hr
        exact Atom.noConfusion hr
      · intro h
        have h' : I.rho x.val y.val = pp := h
        rw [hr] at h'; exact Atom.noConfusion h'
      · intro h
        have h' : I.rho y.val x.val = pp := h
        have : I.rho x.val y.val = ppi := by
          rw [hI.conv_ y.val x.val y.2 x.2, h']; rfl
        rw [hr] at this; exact Atom.noConfusion this
      · intro h
        have h' : I.rho x.val y.val = dr := h
        rw [hr] at h'; exact Atom.noConfusion h'

/-- Relativisation: satisfaction over the domain equals satisfaction over the
    subtype carrier, where every element is in the domain by construction. -/
theorem sat_subtype {α : Type} (I : Interp α) (c : Concept) :
    ∀ (x : α) (hx : I.dom x),
      sat I x c ↔
      sat (⟨fun _ => True, fun a b => I.rho a.val b.val,
            fun n a => I.val n a.val⟩ : Interp {v : α // I.dom v}) ⟨x, hx⟩ c := by
  induction c with
  | top => intro x hx; exact Iff.rfl
  | bot => intro x hx; exact Iff.rfl
  | atom a => intro x hx; exact Iff.rfl
  | natom a => intro x hx; exact Iff.rfl
  | and c d ihc ihd =>
      intro x hx
      exact ⟨fun h => ⟨(ihc x hx).mp h.1, (ihd x hx).mp h.2⟩,
             fun h => ⟨(ihc x hx).mpr h.1, (ihd x hx).mpr h.2⟩⟩
  | or c d ihc ihd =>
      intro x hx
      exact ⟨fun h => h.imp (ihc x hx).mp (ihd x hx).mp,
             fun h => h.imp (ihc x hx).mpr (ihd x hx).mpr⟩
  | ex r c ih =>
      intro x hx
      constructor
      · rintro ⟨y, hy, hr, hs⟩
        exact ⟨⟨y, hy⟩, trivial, hr, (ih y hy).mp hs⟩
      · rintro ⟨v, -, hr, hs⟩
        exact ⟨v.val, v.2, hr, (ih v.val v.2).mpr hs⟩
  | all r c ih =>
      intro x hx
      constructor
      · intro h v _ hr
        exact (ih v.val v.2).mp (h v.val v.2 hr)
      · intro h y hy hr
        exact (ih y hy).mpr (h ⟨y, hy⟩ trivial hr)

/-- Every model of RCC5 can be turned into one that consists of sets: `odOfModel` reads the model as
    an ordered-disjoint structure, and `odNet_setSat` realizes that structure by sets. -/
theorem satisfiable_setSat {C0 : Concept} (h : Satisfiable C0) :
    SetSatisfiable C0 := by
  obtain ⟨α, I, hI, x, hx, hsat⟩ := h
  have hEq : (fun (a b : {v : α // I.dom v}) => I.rho a.val b.val)
      = odNet (odOfModel hI) :=
    funext (fun a => funext (fun b => (odNet_odOfModel hI a b).symm))
  refine odNet_setSat (odOfModel hI) (fun n a => I.val n a.val) ⟨x, hx⟩ ?_
  have hI2 : (⟨fun _ => True, odNet (odOfModel hI), fun n a => I.val n a.val⟩ :
        Interp {v : α // I.dom v})
      = ⟨fun _ => True, fun a b => I.rho a.val b.val, fun n a => I.val n a.val⟩ := by
    rw [hEq]
  rw [hI2]
  exact (sat_subtype I C0 x hx).mp hsat

/-- Satisfiability with the composition table and satisfiability by sets are the same property. -/
theorem satisfiable_iff_set (C0 : Concept) : Satisfiable C0 ↔ SetSatisfiable C0 :=
  ⟨satisfiable_setSat, setSat_sound⟩

open Atom

theorem enum_sub {α : Type} (p : α → Prop) :
    ∀ l : List α, ∃ l' : List {x : α // p x},
      ∀ (x : α) (hx : p x), x ∈ l → (⟨x, hx⟩ : {x : α // p x}) ∈ l'
  | [] => ⟨[], fun _ _ h => nomatch h⟩
  | a :: as => by
    obtain ⟨l', hl'⟩ := enum_sub p as
    rcases Classical.em (p a) with ha | ha
    · refine ⟨⟨a, ha⟩ :: l', ?_⟩
      intro x hx hmem
      cases hmem with
      | head => exact .head _
      | tail _ h => exact .tail _ (hl' x hx h)
    · refine ⟨l', ?_⟩
      intro x hx hmem
      cases hmem with
      | head => exact absurd hx ha
      | tail _ h => exact hl' x hx h

end ALCIRCC5
