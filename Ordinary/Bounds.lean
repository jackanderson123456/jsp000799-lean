import Ordinary.Fourteen
import Ordinary.Nineteen
import Ordinary.Plane
import Mathlib.Tactic.Zify

/-! Explicit lower bounds, including the rounding errors. -/

namespace Ordinary

private theorem arithmetic3 (m s : ℕ) (hs : s ≤ 5) (hm : s ≤ m) :
    (6*m+s)^2 ≤ 12*(3*m*(m-s+2)) + 28*(6*m+s) := by
  zify [hm]
  nlinarith [show (0 : ℤ) ≤ s by omega, show (s : ℤ) ≤ 5 by omega,
    show (0 : ℤ) ≤ m by omega, mul_nonneg (show (0 : ℤ) ≤ m by omega)
      (show (0 : ℤ) ≤ 5-s by omega)]

/-- Every n from 30 onwards, with no ordinary triangle. -/
theorem triangle_free (n : ℕ) (hn : 30 ≤ n) :
    ∃ P : Finset (ℝ × ℝ), P.card = n ∧ NoFour P ∧ Free P (Ord P) 3 ∧
      n^2 ≤ 12*lines P + 28*n := by
  let m := n/6
  let s := n%6
  have hm : 5 ≤ m := by unfold m; omega
  have hs : s ≤ 5 := by unfold s; omega
  have he : 6*m+s = n := by unfold m s; omega
  let : NeZero m := ⟨by omega⟩
  obtain ⟨X,hx,hf,hc⟩ := seven m s hm hs
  obtain ⟨P,hp,h₄,h₃,hl⟩ := realize X hf
  refine ⟨P,hp.trans (hx.trans he),h₄,h₃,?_⟩
  have he' : 2*(3*m*(m-s+2)) ≤ arcs X := by
    rw [show 2*(3*m*(m-s+2)) = 6*m*(m-s+2) by ring]
    exact hc
  have h := arithmetic3 m s hs (by omega)
  rw [he] at h
  omega

private theorem arithmetic4 (m l : ℕ) (hl : l ≤ 6*m)
    (h₁ : 23*m ≤ 3*(6*m+l)+11) (h₂ : 3*(6*m+l) ≤ 23*m+11) :
    4*(6*m+l)^2 + 23*(6*m+l) ≤ 23*(3*m*(m+2) + l*(6*m-l+1)) + 363 := by
  zify [hl] at *
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

/-- For every n from 25 onwards the ordinary-line graph can be K₄-free
with at least (4n² + 23n − 363)/23 ordinary lines. -/
theorem four_free (n : ℕ) (hn : 25 ≤ n) :
    ∃ P : Finset (ℝ × ℝ), P.card = n ∧ NoFour P ∧ Free P (Ord P) 4 ∧
      4*n^2 + 23*n ≤ 23*lines P + 363 := by
  let m := (3*n+11)/23
  let l := n-6*m
  have h₁ : 23*m ≤ 3*n+11 := by unfold m; omega
  have h₂ : 3*n ≤ 23*m+11 := by unfold m; omega
  have he : 6*m+l = n := by unfold l; omega
  have hl : l ≤ 3*m := by omega
  let : NeZero m := ⟨by omega⟩
  obtain ⟨X,hx,hf,hc⟩ := fourteen m l hl
  obtain ⟨P,hp,h₄,hf',hlines⟩ := realize X hf
  refine ⟨P,hp.trans (hx.trans he),h₄,hf',?_⟩
  have he' : 2*(3*m*(m+2)+l*(6*m-l+1)) ≤ arcs X := by
    rw [show 2*(3*m*(m+2)+l*(6*m-l+1)) =
        6*m*(m+2)+2*(l*(6*m-l+1)) by ring]
    exact hc
  have h := arithmetic4 m l (by omega) (by rwa [he]) (by rwa [he])
  rw [he] at h
  omega

/-- A stronger bound for every positive multiple of nine. -/
theorem nine_dvd (n : ℕ) (hn : 0 < n) (hd : 9 ∣ n) :
    ∃ P : Finset (ℝ × ℝ), P.card = n ∧ NoFour P ∧ Free P (Ord P) 4 ∧
      2*n^2 + 9*n ≤ 9*lines P := by
  obtain ⟨m,rfl⟩ := hd
  let : NeZero m := ⟨by omega⟩
  obtain ⟨X,hx,hf,hc⟩ := nineteen m
  obtain ⟨P,hp,h₄,hf',hlines⟩ := realize X hf
  refine ⟨P,hp.trans hx,h₄,hf',?_⟩
  have h : 2*(2*(9*m)^2 + 9*(9*m)) = 9*(9*m*(4*m+2)) := by ring
  have h' : 9*m*(4*m+2) = 2*(9*m*(2*m+1)) := by ring
  omega

end Ordinary
