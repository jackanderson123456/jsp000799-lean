import Mathlib.Data.Finset.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card

namespace Ordinary

open Finset

/-- Two distinct indices are adjacent when the cyclic third index is missing
or coincides with one of them. -/
def PadAdj {m : ℕ} (T : Finset (ZMod m)) (x y : ZMod m) : Prop :=
  x ≠ y ∧ (-(x+y) ∉ T ∨ -(x+y) = x ∨ -(x+y) = y)

/-- Twice the number of ordinary lines, counting both orientations. -/
noncomputable def arcs {m : ℕ} (T : Finset (ZMod m)) : ℕ := by
  classical
  exact ((T ×ˢ T).filter (fun a => PadAdj T a.1 a.2)).card

/-- Exclusion of a clique on r or more vertices. -/
def Free {α : Type} (S : Finset α) (A : α → α → Prop) (r : ℕ) : Prop :=
  ∀ B : Finset α, B ⊆ S → (∀ x ∈ B, ∀ y ∈ B, x ≠ y → A x y) → B.card < r

theorem Free.mono {α : Type} {S : Finset α} {A : α → α → Prop} {r t : ℕ}
    (h : Free S A r) (ht : r ≤ t) : Free S A t :=
  fun B hB hA => lt_of_lt_of_le (h B hB hA) ht

theorem free3 {α : Type} {S : Finset α} {A : α → α → Prop}
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, A x y → A x z → ¬ A y z) : Free S A 3 := by
  intro B hb he
  by_contra! hB
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp (show 2 < B.card from hB)
  exact h x (hb hx) y (hb hy) z (hb hz) (he x hx y hy hxy)
    (he x hx z hz hxz) (he y hy z hz hyz)

end Ordinary
