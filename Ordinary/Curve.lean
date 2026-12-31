import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Ordinary

open Real

/-- The affine determinant test. -/
def Col (P Q R : ℝ × ℝ) : Prop :=
  (Q.1-P.1)*(R.2-P.2) = (Q.2-P.2)*(R.1-P.1)

private noncomputable def chart (t a : ℝ) : ℝ × ℝ :=
  (sin a / sin (a+t), sin a ^ 3 / sin (a+t))

private theorem chart_sep {t a b : ℝ} (ht : sin t ≠ 0)
    (ha : sin (a+t) ≠ 0) (hb : sin (b+t) ≠ 0)
    (hab : sin (a-b) ≠ 0) : chart t a ≠ chart t b := by
  intro h
  have hp : sin a / sin (a+t) = sin b / sin (b+t) := congrArg Prod.fst h
  have he := (div_eq_div_iff ha hb).mp hp
  have hx : sin (a-b) * sin t = 0 := by
    rw [sin_add, sin_add] at he
    rw [sin_sub]
    linear_combination he
  exact mul_ne_zero hab ht hx

private noncomputable def area (a b c : ℝ) : ℝ :=
  sin a ^ 3 * sin (c-b) + sin b ^ 3 * sin (a-c) + sin c ^ 3 * sin (b-a)

/-- Homogenizing the three terms to degree three in each sine-cosine pair
makes the trigonometric factorization a polynomial identity. -/
private theorem area_formula (a b c : ℝ) :
    area a b c = sin (a+b+c) * sin (a-b) * sin (b-c) * sin (c-a) := by
  calc
    _ = sin a ^ 3 * sin (c-b) * (sin b ^ 2 + cos b ^ 2) * (sin c ^ 2 + cos c ^ 2) +
      sin b ^ 3 * sin (a-c) * (sin c ^ 2 + cos c ^ 2) * (sin a ^ 2 + cos a ^ 2) +
      sin c ^ 3 * sin (b-a) * (sin a ^ 2 + cos a ^ 2) * (sin b ^ 2 + cos b ^ 2) := by
        simp only [area, sin_sq_add_cos_sq, mul_one]
    _ = _ := by
      simp only [sin_add, cos_add, sin_sub]
      ring

private theorem chart_col {t a b c : ℝ} (ht : sin t ≠ 0)
    (ha : sin (a+t) ≠ 0) (hb : sin (b+t) ≠ 0) (hc : sin (c+t) ≠ 0) :
    Col (chart t a) (chart t b) (chart t c) ↔ area a b c = 0 := by
  have h :
      ((sin b / sin (b+t) - sin a / sin (a+t)) *
        (sin c ^ 3 / sin (c+t) - sin a ^ 3 / sin (a+t)) -
       (sin b ^ 3 / sin (b+t) - sin a ^ 3 / sin (a+t)) *
        (sin c / sin (c+t) - sin a / sin (a+t))) =
       area a b c * sin t / (sin (a+t) * sin (b+t) * sin (c+t)) := by
    field_simp
    simp only [area, sin_sub, sin_add]
    ring
  simp only [Col, chart]
  rw [← sub_eq_zero, h, div_eq_zero_iff, mul_eq_zero, mul_eq_zero, mul_eq_zero]
  simp [ht, ha, hb, hc]

private noncomputable def angle (M : ℕ) (a : ZMod M) : ℝ :=
  (a.val : ℝ) * π / M

private noncomputable def offset (M : ℕ) : ℝ := π / (2 * (M : ℝ))

private theorem offset_pos (M : ℕ) [NeZero M] : 0 < sin (offset M) := by
  have hm : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hm' : (0 : ℝ) < M := by linarith
  apply sin_pos_of_pos_of_lt_pi
  · unfold offset
    positivity
  · rw [offset, div_lt_iff₀ (by positivity : 0 < 2 * (M : ℝ))]
    exact lt_mul_of_one_lt_right pi_pos (by linarith)

private theorem chart_pos {M : ℕ} [NeZero M] (a : ZMod M) :
    0 < sin (angle M a + offset M) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hv : (a.val : ℝ) + 1 ≤ M := by exact_mod_cast a.val_lt
  apply sin_pos_of_pos_of_lt_pi
  · unfold angle offset
    positivity
  · have h : angle M a + offset M = ((a.val : ℝ) + 1/2) * π / M := by
      unfold angle offset
      field_simp
    rw [h, div_lt_iff₀ hm, mul_comm π]
    exact mul_lt_mul_of_pos_right (by linarith) pi_pos

private theorem sin_index (M : ℕ) [NeZero M] (x : ℤ) :
    sin ((x : ℝ) * π / M) = 0 ↔ (x : ZMod M) = 0 := by
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [sin_eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hx : (x : ℝ) = (M : ℝ) * (q : ℝ) := by
      apply mul_right_cancel₀ pi_ne_zero
      rw [← (eq_div_iff hm).mp hq]
      ring
    exact_mod_cast hx
  · rintro ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    push_cast
    field_simp

private theorem angle_ne {M : ℕ} [NeZero M] {a b : ZMod M} (h : a ≠ b) :
    sin (angle M a - angle M b) ≠ 0 := by
  have e : angle M a - angle M b = (((a.val : ℤ) - b.val : ℤ) : ℝ) * π / M := by
    unfold angle
    push_cast
    ring
  rw [e, ne_eq, sin_index, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero]
  exact h

private theorem angle_sum {M : ℕ} [NeZero M] (a b c : ZMod M) :
    sin (angle M a + angle M b + angle M c) = 0 ↔ a+b+c = 0 := by
  have e : angle M a + angle M b + angle M c =
      (((a.val : ℤ) + b.val + c.val : ℤ) : ℝ) * π / M := by
    unfold angle
    push_cast
    ring
  rw [e, sin_index]
  simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- An explicit real configuration with collinearity governed by the
sum of the three indices in the cyclic group. -/
theorem curve (M : ℕ) [NeZero M] :
    ∃ f : ZMod M → ℝ × ℝ, Function.Injective f ∧ ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      (Col (f a) (f b) (f c) ↔ a+b+c=0) := by
  have ht := (offset_pos M).ne'
  refine ⟨fun a => chart (offset M) (angle M a), ?_, ?_⟩
  · intro a b hab
    by_contra h
    exact chart_sep ht (chart_pos a).ne' (chart_pos b).ne' (angle_ne h) hab
  · intro a b c hab hac hbc
    rw [chart_col ht (chart_pos a).ne' (chart_pos b).ne' (chart_pos c).ne', area_formula]
    simp only [mul_eq_zero, angle_ne hab, angle_ne hbc, angle_ne hac.symm, or_false, angle_sum]

end Ordinary
