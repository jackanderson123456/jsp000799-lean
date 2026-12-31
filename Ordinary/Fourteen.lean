import Ordinary.Seven
import Ordinary.Mixed

/-! A variable-size third colour class. Use six complete even classes and
an arbitrary selection from three odd classes. -/

namespace Ordinary

open Finset

namespace Mod14

private def A : Finset (ZMod 14) := {2,4,6,8,10,12}
private def D : Finset (ZMod 14) := {1,3,5}

private theorem size : A.card = 6 := by decide

private def color (a : ZMod 14) : Fin 3 :=
  if a ∈ D then 2 else if a ∈ ({2,4,8} : Finset (ZMod 14)) then 0 else 1

private theorem same : ∀ a ∈ A ∪ D, ∀ b ∈ A ∪ D, color a = color b →
    -(a+b) ∈ A ∧ -(a+b) ≠ a ∧ -(a+b) ≠ b := by decide

private theorem mixed : ∀ a ∈ A, ∀ b ∈ D, a ≠ b ∧ -(a+b) ∉ A := by decide

private theorem even : ∀ a ∈ A, ∀ b ∈ A, -(a+b) ∉ D := by decide

private theorem three_colors {m : ℕ} [NeZero m] (C : Finset (ZMod (14*m)))
    (hc : C ⊆ block m D) : Free (block m A ∪ C) (PadAdj (block m A ∪ C)) 4 := by
  have hproj : ∀ x ∈ block m A ∪ C, proj 14 m x ∈ A ∪ D := by
    intro x hx
    exact mem_union.mpr ((mem_union.mp hx).imp mem_block.mp (fun h => mem_block.mp (hc h)))
  intro B hB hadj
  let c (x : ZMod (14*m)) := color (proj 14 m x)
  have hinj : Set.InjOn c B := by
    intro x hx y hy hxy
    by_contra hne
    exact no_edge (A := A) subset_union_left
      (same _ (hproj x (hB hx)) _ (hproj y (hB hy)) hxy) (hadj x hx y hy hne)
  rw [← card_image_of_injOn hinj]
  exact lt_of_le_of_lt (card_le_univ _) (by simp)

private theorem base (m : ℕ) [NeZero m] : 6*m*(m+2) ≤ arcs (block m A) := by
  simpa [config, size] using count_config A (∅ : Finset (ZMod m)) (fun a => {-a}) 1
    (by decide) (by decide) (by decide)

end Mod14

open Mod14 in
/-- The number of additional points can be chosen freely up to 3m. -/
theorem fourteen (m l : ℕ) [NeZero m] (hl : l ≤ 3*m) :
    ∃ X : Finset (ZMod (14*m)), X.card = 6*m+l ∧ Free X (PadAdj X) 4 ∧
      6*m*(m+2) + 2*(l*(6*m-l+1)) ≤ arcs X := by
  obtain ⟨C,hc,hs⟩ := exists_subset_card_eq (show l ≤ (block m D).card by
    rw [card_block, show D.card = 3 by decide]; exact hl)
  refine ⟨block m A ∪ C, ?_, three_colors _ hc, ?_⟩
  · have hd : Disjoint (block m A) C := disjoint_left.mpr fun _ hx hy =>
      (mixed _ (mem_block.mp hx) _ (mem_block.mp (hc hy))).1 rfl
    rw [card_union_of_disjoint hd, card_block, size, hs]
  · have h := count_mixed A D C hc mixed even (by rw [size, hs]; omega)
    rw [size, hs] at h
    exact (Nat.add_le_add_right (base m) _).trans h

end Ordinary
