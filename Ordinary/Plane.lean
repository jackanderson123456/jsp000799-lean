import Ordinary.Curve
import Ordinary.Basic
import Mathlib.Data.Finset.Preimage

namespace Ordinary

open Finset

/-- The line through two distinct points contains no other point of P. -/
def Ord (P : Finset (ℝ × ℝ)) (a b : ℝ × ℝ) : Prop :=
  a ≠ b ∧ ∀ c ∈ P, Col a b c → c = a ∨ c = b

/-- Each ordinary line is counted in its two orientations. -/
noncomputable def lines (P : Finset (ℝ × ℝ)) : ℕ := by
  classical
  exact ((P ×ˢ P).filter (fun p => Ord P p.1 p.2)).card / 2

/-- Any line through two distinct points of P has at most one further point in P. -/
def NoFour (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d →
    Col a b c → Col a b d → c = d

/-- Realize the cyclic adjacency rule by ordinary lines. The unique candidate
for a third point on the line through indices x and y is the index -(x+y). -/
theorem realize {m r : ℕ} [NeZero m] (T : Finset (ZMod m)) (h : Free T (PadAdj T) r) :
    ∃ P : Finset (ℝ × ℝ), P.card = T.card ∧ NoFour P ∧ Free P (Ord P) r ∧
      lines P = arcs T / 2 := by
  classical
  obtain ⟨g, hg, hcol⟩ := curve m
  let f : ZMod m ↪ ℝ × ℝ := ⟨g, hg⟩
  have third {x y z : ZMod m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
      Col (f x) (f y) (f z) ↔ -(x+y) = z := by
    rw [neg_eq_iff_add_eq_zero]
    exact hcol x y z hxy hxz hyz
  have adj (x y : ZMod m) : Ord (T.map f) (f x) (f y) ↔ PadAdj T x y := by
    simp only [Ord, forall_mem_map, ne_eq, f.injective.eq_iff, PadAdj]
    constructor
    · rintro ⟨hxy, ho⟩
      refine ⟨hxy, ?_⟩
      by_contra! hn
      have hc := (third hxy hn.2.1.symm hn.2.2.symm).mpr rfl
      exact (ho _ hn.1 hc).elim hn.2.1 hn.2.2
    · rintro ⟨hxy, h3⟩
      refine ⟨hxy, ?_⟩
      intro z hz hc
      by_contra! hne
      rw [(third hxy hne.1.symm hne.2.symm).mp hc] at h3
      exact (h3.resolve_left (not_not.mpr hz)).elim hne.1 hne.2
  refine ⟨T.map f, card_map f, ?_, ?_, ?_⟩
  · simp only [NoFour, forall_mem_map, ne_eq, f.injective.eq_iff]
    intro x _ y _ z _ w _ hxy hxz hyz hxw hyw hz hw
    exact ((third hxy hxz hyz).mp hz).symm.trans ((third hxy hxw hyw).mp hw)
  · intro B hB hc
    obtain ⟨U, hU, rfl⟩ := subset_map_iff.mp hB
    rw [card_map]
    apply h U hU
    intro x hx y hy hxy
    exact (adj x y).mp (hc _ (mem_map_of_mem f hx) _ (mem_map_of_mem f hy)
      (f.injective.ne hxy))
  · unfold lines arcs
    rw [← prodMap_map_product, filter_map, card_map]
    congr 2
    apply filter_congr
    exact fun p _ => adj p.1 p.2

end Ordinary
