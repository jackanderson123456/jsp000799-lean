import Ordinary.Counting
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Ordinary

open Finset

private theorem both_directions {n : ℕ} (B C : Finset (ZMod n)) (d : ℕ)
    (hdis : Disjoint B C)
    (hold : ∀ x ∈ B, ∀ y ∈ B, PadAdj B x y → PadAdj (B ∪ C) x y)
    (hrow : ∀ x ∈ C, ∃ Y : Finset (ZMod n), Y ⊆ B ∧ d ≤ Y.card ∧
      ∀ y ∈ Y, PadAdj (B ∪ C) x y) :
    arcs B + 2 * (C.card * d) ≤ arcs (B ∪ C) := by
  classical
  let e (x y : ZMod n) : ℕ := if PadAdj (B ∪ C) x y then 1 else 0
  have hsym (x y : ZMod n) : e x y = e y x := by
    have h : PadAdj (B ∪ C) x y ↔ PadAdj (B ∪ C) y x := by
      rw [PadAdj, PadAdj, add_comm y x, ne_comm (a := y), or_comm (a := -(x+y) = y)]
    simp only [e, h]
  have ho : arcs B ≤ ∑ x ∈ B, ∑ y ∈ B, e x y := by
    unfold arcs
    rw [Finset.card_filter, sum_product]
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y hy
    dsimp only [e]
    split
    · next h => simp [hold x hx y hy h]
    · exact Nat.zero_le _
  have hc : C.card * d ≤ ∑ x ∈ C, ∑ y ∈ B, e x y := by
    calc
      _ = ∑ _ ∈ C, d := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        obtain ⟨Y,hY,hy,he⟩ := hrow x hx
        change d ≤ ∑ y ∈ B, if PadAdj (B ∪ C) x y then 1 else 0
        rw [← Finset.card_filter]
        exact hy.trans (card_le_card fun y h => mem_filter.mpr ⟨hY h, he y h⟩)
  have hr : (∑ x ∈ B, ∑ y ∈ C, e x y) = ∑ x ∈ C, ∑ y ∈ B, e x y := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => hsym x y
  have total : arcs (B ∪ C) = ∑ x ∈ B ∪ C, ∑ y ∈ B ∪ C, e x y := by
    rw [arcs, Finset.card_filter, sum_product]
  rw [total, sum_union hdis]
  simp only [sum_union hdis, sum_add_distrib, hr]
  omega

/-- Adding C preserves the old ordinary pairs. For each new point x, at most
|C|-1 old partners can be lost, since x itself is not a third distinct point. -/
theorem count_mixed {p m : ℕ} [NeZero p] [NeZero m] (A D : Finset (ZMod p))
    (C : Finset (ZMod (p*m))) (hc : C ⊆ block m D)
    (hd : ∀ a ∈ A, ∀ b ∈ D, a ≠ b ∧ -(a+b) ∉ A)
    (hh : ∀ a ∈ A, ∀ b ∈ A, -(a+b) ∉ D)
    (hsize : C.card ≤ A.card * m) :
    arcs (block m A) + 2 * (C.card * (A.card * m - C.card + 1)) ≤
      arcs (block m A ∪ C) := by
  apply both_directions
  · exact disjoint_left.mpr fun _ hx hy =>
      (hd _ (mem_block.mp hx) _ (mem_block.mp (hc hy))).1 rfl
  · intro x hx y hy he
    refine ⟨he.1, he.2.imp_left ?_⟩
    intro h hmem
    rcases mem_union.mp hmem with h₁ | h₂
    · exact h h₁
    exact hh _ (mem_block.mp hx) _ (mem_block.mp hy) (by simpa using hc h₂)
  · intro x hx
    let bad := (C.erase x).image fun z => -(x+z)
    refine ⟨block m A \ bad, sdiff_subset, ?_, ?_⟩
    · have hb : bad.card ≤ (C.erase x).card := card_image_le
      rw [card_erase_of_mem hx] at hb
      have hu := le_card_sdiff bad (block m A)
      rw [card_block] at hu
      have hp := card_pos.mpr ⟨x,hx⟩
      omega
    · intro y hy
      obtain ⟨hy,hbad⟩ := mem_sdiff.mp hy
      obtain ⟨hne,hout⟩ := hd _ (mem_block.mp hy) _ (mem_block.mp (hc hx))
      refine ⟨fun h => hne (congrArg (proj p m) h.symm), ?_⟩
      by_cases h : -(x+y) = x
      · exact .inr (.inl h)
      left
      intro hz
      rcases mem_union.mp hz with hz | hz
      · exact hout (by simpa [add_comm] using hz)
      exact hbad (mem_image.mpr ⟨-(x+y),mem_erase.mpr ⟨h,hz⟩,by abel⟩)

end Ordinary
