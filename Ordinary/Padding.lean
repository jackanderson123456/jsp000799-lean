import Ordinary.Basic

namespace Ordinary

open Finset

variable {m : ℕ} {T : Finset (ZMod m)} {x y : ZMod m}

private def TriFree (S : Finset (ZMod m)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, PadAdj S x y → PadAdj S x z → ¬ PadAdj S y z

private theorem three_distinct {a : ZMod m} (ha : a ≠ 0) (hn : a ≠ -a)
    (h₀ : 0 ∈ T) (h₁ : a ∈ T) (h₂ : -a ∈ T) :
    ∀ x ∈ ({0,a,-a} : Finset (ZMod m)), ∀ y ∈ ({0,a,-a} : Finset (ZMod m)),
      ¬ PadAdj T x y := by
  intro x hx y hy
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp [PadAdj,ha,hn,Ne.symm ha,Ne.symm hn,h₀,h₁,h₂]

private theorem two_classes {a b : ZMod m} {U : Finset (ZMod m)}
    (ha : a ≠ 0) (hn : a ≠ -a) (hb : b ≠ 0)
    (hu : U ⊆ ({b,-b} : Finset (ZMod m))) :
    TriFree ({0,a,-a} ∪ U) := by
  let A : Finset (ZMod m) := {0,a,-a}
  let S := A ∪ U
  have h₀ : 0 ∈ S := by simp [S,A]
  have hA : ∀ x ∈ A, ∀ y ∈ A, ¬ PadAdj S x y :=
    three_distinct ha hn h₀ (by simp [S,A]) (by simp [S,A])
  have hU : ∀ x ∈ U, ∀ y ∈ U, ¬ PadAdj S x y := by
    intro x hx y hy
    have h₁ := hu hx
    have h₂ := hu hy
    simp only [mem_insert, mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      simp [PadAdj, hb, Ne.symm hb, h₀]
  intro x hx y hy z hz hxy hxz hyz
  rcases mem_union.mp hx with hx|hx
  · have hy' := (mem_union.mp hy).resolve_left (fun h => hA x hx y h hxy)
    have hz' := (mem_union.mp hz).resolve_left (fun h => hA x hx z h hxz)
    exact hU y hy' z hz' hyz
  · have hy' := (mem_union.mp hy).resolve_right (fun h => hU x hx y h hxy)
    have hz' := (mem_union.mp hz).resolve_right (fun h => hU x hx z h hxz)
    exact hA y hy' z hz' hyz

/-- Begin with {0, ±2} and append any required subset of {±1}. -/
private theorem build (m s : ℕ) [NeZero m] (hm : 5 ≤ m) (hl : 3 ≤ s) (hs : s ≤ 5) :
    ∃ T : Finset (ZMod m), T.card = s ∧
      TriFree T := by
  let a : ZMod m := ((2 : ℕ) : ZMod m)
  let b : ZMod m := 1
  have ha : a.val = 2 := ZMod.val_cast_of_lt (by omega)
  have hb : b.val = 1 := (ZMod.val_one_eq_one_mod m).trans (Nat.mod_eq_of_lt (by omega))
  have ha₀ : a ≠ 0 := (ZMod.val_ne_zero _).mp (by omega)
  have hb₀ : b ≠ 0 := (ZMod.val_ne_zero _).mp (by omega)
  have ha' : (-a).val = m - a.val := by rw [ZMod.neg_val, ite_eq_right ha₀]
  have hb' : (-b).val = m - b.val := by rw [ZMod.neg_val, ite_eq_right hb₀]
  have hne {u v : ZMod m} (h : u.val ≠ v.val) : u ≠ v := fun e => h (congrArg ZMod.val e)
  have hn : a ≠ -a := hne (by omega)
  let A : Finset (ZMod m) := {0,a,-a}
  let B : Finset (ZMod m) := {b,-b}
  have hA : A.card = 3 :=
    card_eq_three.mpr ⟨0,a,-a,Ne.symm ha₀,hne (by rw [ZMod.val_zero]; omega),hn,rfl⟩
  have hB : B.card = 2 := card_eq_two.mpr ⟨b,-b,hne (by omega),rfl⟩
  obtain ⟨U,hU,hc⟩ := exists_subset_card_eq (show s-3 ≤ B.card by omega)
  have hdis : Disjoint A U := by
    apply disjoint_left.mpr
    intro u hu hu'
    have huB := hU hu'
    simp only [A, B, mem_insert, mem_singleton] at hu huB
    rcases hu with rfl|rfl|rfl <;> rcases huB with h|h <;>
      exact hne (by have := ZMod.val_zero (n := m); omega) h
  refine ⟨A ∪ U, ?_, two_classes ha₀ hn hb₀ hU⟩
  rw [card_union_of_disjoint hdis]
  omega

/-- A triangle-free padding set of each size up to five. -/
theorem pad3 (m s : ℕ) [NeZero m] (hm : 5 ≤ m) (hs : s ≤ 5) :
    ∃ T : Finset (ZMod m), T.card = s ∧
      ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, PadAdj T x y → PadAdj T x z → ¬ PadAdj T y z := by
  by_cases h : 3 ≤ s
  · obtain ⟨T,ht,hf⟩ := build m s hm h hs
    exact ⟨T,ht,hf⟩
  have he : s ≤ (univ : Finset (ZMod m)).card := by rw [card_univ, ZMod.card]; omega
  obtain ⟨T,_,ht⟩ := exists_subset_card_eq he
  refine ⟨T,ht,?_⟩
  intro x hx y hy z hz hxy hxz hyz
  have hc : ({x,y,z} : Finset (ZMod m)).card = 3 :=
    card_eq_three.mpr ⟨x,y,z,hxy.1,hxz.1,hyz.1,rfl⟩
  have hl := card_le_card (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
  omega

end Ordinary
