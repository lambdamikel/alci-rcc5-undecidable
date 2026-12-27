module

public import ALCIRCC5.Undecidability

@[expose] public section

/-!
# The machines of the literature

Written by Astra 6.3 (OpenAI) as part of its review of the proof.
-/

namespace ALCIRCC5

namespace CM2

def shift (d : Nat) (s : Cfg) : Cfg := ⟨d+s.pc,s.a,s.b⟩

theorem size (P : List Op) (x : Cfg) :
    (compile P x).length = offset x + P.length := by simp [compile]

theorem fetchInit (P : List Op) (x : Cfg) (i : Nat) (h : i < offset x) :
    (compile P x)[i]? = some (initOp x i) := by
  unfold compile
  rw [List.getElem?_append_left (by simpa using h), List.getElem?_map,
    List.getElem?_range h]
  rfl

theorem loading (P : List Op) (x : Cfg) (i : Nat) (h : i ≤ x.a+x.b) :
    conf (compile P x) i = ⟨i, min i x.a, i-x.a⟩ := by
  induction i with
  | zero => simp [conf]
  | succ i ih =>
    rw [conf, ih (by omega)]
    unfold step
    rw [fetchInit P x i (by unfold offset; omega)]
    by_cases hi : i < x.a
    · simp only [initOp, ite_eq_left hi]
      congr 1 <;> omega
    · have hi' : i < x.a + x.b := by omega
      simp only [initOp, ite_eq_right hi, ite_eq_left hi']
      congr 1 <;> omega

theorem extra (P : List Op) (x : Cfg) :
    conf (compile P x) (x.a+x.b+1) = ⟨x.a+x.b+1,x.a+1,x.b⟩ := by
  rw [conf, loading P x _ (Nat.le_refl _)]
  unfold step
  rw [fetchInit P x (x.a+x.b) (by unfold offset; omega)]
  simp [initOp, Nat.min_eq_right (Nat.le_add_right _ _)]

theorem init (P : List Op) (x : Cfg) :
    conf (compile P x) (offset x) = shift (offset x) x := by
  change conf _ (x.a+x.b+1+1) = _
  rw [conf, extra]
  unfold step
  rw [fetchInit P x (x.a+x.b+1) (by unfold offset; omega)]
  simp [initOp, shift, show ¬ x.a+x.b+1 < x.a by omega,
    show ¬ x.a+x.b+1 < x.a+x.b by omega]

theorem simStep (P : List Op) (x s : Cfg) :
    step (compile P x) (shift (offset x) s) = shift (offset x) (tick P s) := by
  have fetch : (compile P x)[offset x + s.pc]? =
      P[s.pc]?.map (relocate (offset x) s.pc) := by
    unfold compile
    rw [List.getElem?_append_right (by simp)]
    simp [List.getElem?_mapIdx]
  simp only [step, shift, fetch, tick]
  cases he : P[s.pc]? with
  | none => rfl
  | some op =>
    cases op with
    | inc r => cases r <;> rfl
    | dec r q =>
      cases r
      · by_cases h : s.a = 0 <;> simp [relocate, h]
      · by_cases h : s.b = 0 <;> simp [relocate, h]

theorem simulation (P : List Op) (x : Cfg) (k : Nat) :
    conf (compile P x) (offset x + k) = shift (offset x) (run P x k) := by
  induction k with
  | zero => exact init P x
  | succ k ih => rw [Nat.add_succ, conf, ih, simStep, run]

theorem compile_correct (P : List Op) (x : Cfg) : Halts (compile P x) ↔ Terminates P x := by
  constructor
  · rintro ⟨i, hi⟩
    rw [size] at hi
    have h : offset x ≤ i := by
      by_cases h0 : i ≤ x.a + x.b
      · rw [loading P x i h0] at hi
        simp only [offset] at hi
        omega
      by_cases h1 : i = x.a + x.b + 1
      · rw [h1, extra] at hi
        simp only [offset] at hi
        omega
      unfold offset
      omega
    rw [← Nat.add_sub_of_le h, simulation] at hi
    exact ⟨i-offset x, Nat.le_of_add_le_add_left hi⟩
  · rintro ⟨k, hk⟩
    refine ⟨offset x + k, ?_⟩
    rw [size, simulation]
    exact Nat.add_le_add_left hk _

theorem general (P : List Op) (x : Cfg) :
    Satisfiable (enc .bot (compile P x)) ↔ ¬ Terminates P x := by
  rw [enc_general, compile_correct]

theorem finite (P : List Op) (x : Cfg) :
    FinSatisfiable (enc .top (compile P x)) ↔ Terminates P x :=
  (enc_finite _).trans (compile_correct P x)

end CM2

end ALCIRCC5
