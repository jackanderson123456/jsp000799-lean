import Ordinary.Counting

/-! A three-colouring for the nine complete classes modulo 19. -/

namespace Ordinary

open Finset

namespace Mod19

private def A : Finset (ZMod 19) := {1,17,4,11,16,6,7,5,9}

private def D (a : ZMod 19) := A.filter fun b => -(a+b) ∉ A

private def color (a : ZMod 19) : Fin 3 :=
  if a ∈ ({1,11,7} : Finset (ZMod 19)) then 0
  else if a ∈ ({17,16,5} : Finset (ZMod 19)) then 1 else 2

private theorem size : A.card = 9 := by decide

private theorem degree : ∀ a ∈ A, (D a).card = 4 := by decide

private theorem tangents : ∀ a ∈ A, dbl a ∈ A ∧ a ≠ dbl a ∧ a ≠ dbl (dbl a) := by
  decide

private theorem same : ∀ a ∈ A, ∀ b ∈ A, color a = color b →
    -(a+b) ∈ A ∧ -(a+b) ≠ a ∧ -(a+b) ≠ b := by
  decide

private theorem neighbors : ∀ a ∈ A, ∀ b ∈ D a, b ∈ A ∧ a ≠ b ∧ -(a+b) ∉ A := by
  intro a ha b hb
  obtain ⟨hb,hc⟩ := mem_filter.mp hb
  refine ⟨hb, ?_, hc⟩
  rintro rfl
  exact hc (tangents a ha).1

private theorem three_colors (m : ℕ) [NeZero m] :
    Free (block m A) (PadAdj (block m A)) 4 := by
  intro B hB hadj
  let c (x : ZMod (19*m)) := color (proj 19 m x)
  have hinj : Set.InjOn c B := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨hz,hnx,hny⟩ := same _ (mem_block.mp (hB hx)) _ (mem_block.mp (hB hy)) hxy
    rcases (hadj x hx y hy hne).2 with h | h | h
    · exact h (mem_block.mpr (by simpa using hz))
    · exact hnx (by simpa using congrArg (proj 19 m) h)
    · exact hny (by simpa using congrArg (proj 19 m) h)
  rw [← card_image_of_injOn hinj]
  exact lt_of_le_of_lt (card_le_univ _) (by simp)

end Mod19

open Mod19 in
/-- A configuration on 9m vertices with at least 9m(4m+2) ordered ordinary
pairs and no ordinary clique of size four. -/
theorem nineteen (m : ℕ) [NeZero m] :
    ∃ X : Finset (ZMod (19*m)), X.card = 9*m ∧ Free X (PadAdj X) 4 ∧
      9*m*(4*m+2) ≤ arcs X := by
  refine ⟨block m A, by rw [card_block, size], three_colors m, ?_⟩
  simpa [config, size] using count_config A (∅ : Finset (ZMod m)) D 4 degree neighbors tangents

end Ordinary
