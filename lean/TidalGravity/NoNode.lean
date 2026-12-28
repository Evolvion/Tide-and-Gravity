import TidalGravity.Star

/-! A positive pair on an inner sphere stays positive on each compact annulus
if, while both entries are positive, each satisfies a linear lower estimate.
The first possible zero is excluded by a scalar integrating factor. -/

open Filter MeasureTheory Set
namespace TidalGravity.Propagation

theorem positive_pair {a b k j : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (af : AbsolutelyContinuousOnInterval f a b)
    (ag : AbsolutelyContinuousOnInterval g a b)
    (fa : 0 < f a) (ga : 0 < g a)
    (h : ∀ᵐ t : ℝ, t ∈ Icc a b → 0 < f t → 0 < g t →
      k * f t ≤ deriv f t ∧ j * g t ≤ deriv g t) :
    0 < f b ∧ 0 < g b := by
  let S := Icc a b ∩ (fun t => min (f t) (g t)) ⁻¹' Iic 0
  have hc : ContinuousOn (fun t => min (f t) (g t)) (uIcc a b) := by
    have := af.continuousOn
    have := ag.continuousOn
    fun_prop
  rw [uIcc_of_le hab] at hc
  have compact : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  rw [← lt_min_iff]
  by_contra! hbad
  obtain ⟨x,hx,least⟩ := compact.exists_isLeast ⟨b,⟨hab,le_rfl⟩,hbad⟩
  have sub : uIcc a x ⊆ uIcc a b := by
    rw [uIcc_of_le hx.1.1,uIcc_of_le hab]
    exact Icc_subset_Icc_right hx.1.2
  have neq : ∀ᵐ t : ℝ, t ≠ x := by simp [ae_iff]
  have both : ∀ᵐ t : ℝ, t ∈ Icc a x → k*f t ≤ deriv f t ∧ j*g t ≤ deriv g t := by
    filter_upwards [h,neq] with t rule ne ht
    have mem : t ∈ Icc a b := ⟨ht.1,ht.2.trans hx.1.2⟩
    have live : 0 < min (f t) (g t) :=
      lt_of_not_ge fun dead => ne (le_antisymm ht.2 (least ⟨mem,dead⟩))
    exact rule mem (lt_min_iff.mp live).1 (lt_min_iff.mp live).2
  have fx := positive_of_ae_rate (k := fun _ => k) hx.1.1 (af.mono sub)
    intervalIntegrable_const (both.mono fun _ hr ht => (hr ht).1) fa
  have gx := positive_of_ae_rate (k := fun _ => j) hx.1.1 (ag.mono sub)
    intervalIntegrable_const (both.mono fun _ hr ht => (hr ht).2) ga
  exact (lt_min fx gx).not_ge hx.2

end TidalGravity.Propagation
