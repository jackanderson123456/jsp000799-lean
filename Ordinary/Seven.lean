import Ordinary.Counting
import Ordinary.Padding

/-! The six-class triangle-free construction of Alexeev, Putterman,
Sawhney, Sellke and Valiant. We count both directions of all the tangents. -/

namespace Ordinary

open Finset

variable {p m : ℕ} [NeZero p] [NeZero m]

theorem no_edge {A : Finset (ZMod p)} {X : Finset (ZMod (p*m))}
    (hb : block m A ⊆ X) {x y : ZMod (p*m)}
    (h : -(proj p m x + proj p m y) ∈ A ∧ -(proj p m x + proj p m y) ≠ proj p m x ∧
        -(proj p m x + proj p m y) ≠ proj p m y) : ¬ PadAdj X x y := by
  intro hadj
  rcases hadj.2 with h₁ | h₁ | h₁
  · exact h₁ (hb (mem_block.mpr (by simpa using h.1)))
  · exact h.2.1 (by simpa using congrArg (proj p m) h₁)
  · exact h.2.2 (by simpa using congrArg (proj p m) h₁)

/-- Every edge maps to a pair with a missing or repeated third class. -/
private theorem projected {A : Finset (ZMod p)} {T : Finset (ZMod m)}
    {x y : ZMod (p*m)} (h : PadAdj (config A T) x y) :
    -(proj p m x + proj p m y) ∉ A ∨ -(proj p m x + proj p m y) = proj p m x ∨
      -(proj p m x + proj p m y) = proj p m y := by
  by_contra! he
  exact no_edge (A := A) subset_union_left he h

private theorem ker_mem {A : Finset (ZMod p)} (hA : 0 ∉ A)
    {T : Finset (ZMod m)} {x : ZMod (p*m)}
    (hx : x ∈ config A T) (h : proj p m x = 0) : ∃ u ∈ T, incl p m u = x :=
  mem_image.mp ((mem_union.mp hx).resolve_left (fun ha => hA (h ▸ mem_block.mp ha)))

private theorem pull_back {A : Finset (ZMod p)} {T : Finset (ZMod m)}
    {x y : ZMod m} (h : PadAdj (config A T) (incl p m x) (incl p m y)) : PadAdj T x y := by
  refine ⟨fun e => h.1 (congrArg _ e), ?_⟩
  rcases h.2 with h | h | h
  · exact .inl fun hmem => h (mem_union_right _ (mem_image.mpr ⟨_, hmem, by simp⟩))
  · exact .inr (.inl (incl_inj p m (by simpa using h)))
  · exact .inr (.inr (incl_inj p m (by simpa using h)))

namespace Mod7

private def A : Finset (ZMod 7) := {1,2,3,4,5,6}

private def link (a b : ZMod 7) : Prop :=
  -(a+b) ∉ A ∨ -(a+b) = a ∨ -(a+b) = b

private instance (a b : ZMod 7) : Decidable (link a b) := by unfold link; infer_instance

private theorem triangle : ∀ a b c : ZMod 7, link a b → link a c → link b c →
    a = 0 ∧ b = 0 ∧ c = 0 := by decide

private theorem size : A.card = 6 := by decide

private theorem noTriangle {T : Finset (ZMod m)}
    (ht : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, PadAdj T x y → PadAdj T x z → ¬ PadAdj T y z) :
    Free (config A T) (PadAdj (config A T)) 3 := by
  apply free3
  intro x hx y hy z hz hxy hxz hyz
  obtain ⟨hx',hy',hz'⟩ := triangle _ _ _ (projected hxy) (projected hxz) (projected hyz)
  have hA : 0 ∉ A := by decide
  obtain ⟨u,hu,rfl⟩ := ker_mem hA hx hx'
  obtain ⟨v,hv,rfl⟩ := ker_mem hA hy hy'
  obtain ⟨w,hw,rfl⟩ := ker_mem hA hz hz'
  exact ht u hu v hv w hw (pull_back hxy) (pull_back hxz) (pull_back hyz)

end Mod7

open Mod7 in
theorem seven (m s : ℕ) [NeZero m] (hm : 5 ≤ m) (hs : s ≤ 5) :
    ∃ X : Finset (ZMod (7*m)), X.card = 6*m+s ∧ Free X (PadAdj X) 3 ∧
      6*m*(m-s+2) ≤ arcs X := by
  obtain ⟨T,hT,ht⟩ := pad3 m s hm hs
  refine ⟨config A T, by rw [card_config (by decide : 0 ∉ A), size, hT], noTriangle ht, ?_⟩
  simpa [size, hT] using count_config A T (fun a => {-a}) 1
    (by decide) (by decide) (by decide)

end Ordinary
