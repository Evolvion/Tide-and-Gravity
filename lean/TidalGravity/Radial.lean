import TidalGravity.Interior

/-! A zero-frequency sign criterion for the radial pulsation problem.
The flux is Π times the radial derivative. Both the flux and the displacement
variable are absolutely continuous even when the sound speed jumps.
This test does not require the eigenfunctions to have a prescribed node count. -/

open Filter MeasureTheory Set
namespace TidalGravity.Radial

/-- Regular solution of (p y')' + (q + μ w)y = 0. Here μ = ω².
The central sign fixes the arbitrary normalization of a nonzero mode. -/
structure Solution (p q w : ℝ → ℝ) (R μ : ℝ) (y F : ℝ → ℝ) : Prop where
  center : y 0 = 0
  regular : ∃ a : ℝ, 0 < a ∧ ∀ t ∈ Ioc 0 a, 0 < y t
  ac : AbsolutelyContinuousOnInterval y 0 R
  flux_ac : AbsolutelyContinuousOnInterval F 0 R
  rates : ∀ᵐ t : ℝ, t ∈ Ioc 0 R →
    HasDerivAt y (F t/p t) t ∧ HasDerivAt F (-(q t + μ*w t)*y t) t

variable {p q w y F z J : ℝ → ℝ} {R μ : ℝ}

/-- The center term is zero. On an interval of positive displacement a
nonpositive squared frequency makes the Wronskian nondecreasing. -/
private theorem wronskian (s : Solution p q w R 0 z J) (e : Solution p q w R μ y F)
    (hw : ∀ t ∈ Ioc 0 R, 0 < w t) (hz : ∀ t ∈ Ioc 0 R, 0 < z t)
    (hn : μ ≤ 0) {b : ℝ} (hb : b ∈ Ioc 0 R)
    (hy : ∀ t ∈ Ioo 0 b, 0 < y t) : 0 ≤ z b*F b - y b*J b := by
  let W := fun t => z t*F t - y t*J t
  have sub : uIcc 0 b ⊆ uIcc 0 R := by
    rw [uIcc_of_le hb.1.le, uIcc_of_le (hb.1.le.trans hb.2)]
    exact Icc_subset_Icc_right hb.2
  have ac : AbsolutelyContinuousOnInterval W 0 b :=
    ((s.ac.fun_mul e.flux_ac).fun_sub (e.ac.fun_mul s.flux_ac)).mono sub
  have sign : 0 ≤ᵐ[volume.restrict (Icc 0 b)] deriv W := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    have left : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    have right : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff]
    filter_upwards [s.rates,e.rates,left,right] with t hs he l r ht
    have hi : t ∈ Ioo 0 b := ⟨lt_of_le_of_ne ht.1 l.symm,lt_of_le_of_ne ht.2 r⟩
    have live : t ∈ Ioc 0 R := ⟨hi.1,hi.2.le.trans hb.2⟩
    obtain ⟨dz,dJ⟩ := hs live
    obtain ⟨dy,dF⟩ := he live
    change 0 ≤ deriv W t
    have id : deriv W t = -μ*w t*z t*y t := by
      unfold W
      rw [((dz.fun_mul dF).fun_sub (dy.fun_mul dJ)).deriv]
      simp only [div_eq_mul_inv]
      ring
    rw [id]
    exact mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr hn)
      (hw t live).le) (hz t live).le) (hy t hi).le
  have h := intervalIntegral.integral_nonneg_of_ae_restrict hb.1.le sign
  rw [ac.integral_deriv_eq_sub,show W 0 = 0 by simp [W,s.center,e.center],sub_zero] at h
  exact h

/-- If the regular zero-frequency solution is positive and its surface flux
is positive, a regular free-surface eigenmode has ω² > 0. -/
theorem positive_frequency (hR : 0 < R)
    (hp : ∀ t ∈ Ioc 0 R, 0 < p t) (hw : ∀ t ∈ Ioc 0 R, 0 < w t)
    (s : Solution p q w R 0 z J) (hz : ∀ t ∈ Ioc 0 R, 0 < z t) (hj : 0 < J R)
    (e : Solution p q w R μ y F) (free : F R = 0) : 0 < μ := by
  by_contra! hn
  have wr {b : ℝ} (hb : b ∈ Ioc 0 R) := wronskian s e hw hz hn hb
  have pos : ∀ b ∈ Ioc 0 R, 0 < y b := by
    intro b hb
    obtain ⟨a,ha,good⟩ := e.regular
    by_cases h : b ≤ a
    · exact good b ⟨hb.1,h⟩
    have ab := lt_of_not_ge h
    have sub : uIcc a b ⊆ uIcc 0 R := by
      rw [uIcc_of_le ab.le,uIcc_of_le hR.le]
      exact Icc_subset_Icc ha.le hb.2
    have c := (e.ac.mono sub).continuousOn
    rw [uIcc_of_le ab.le] at c
    have compact : IsCompact (Icc a b ∩ y ⁻¹' Iic 0) := isCompact_Icc.of_isClosed_subset
      (c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    by_contra! bad
    obtain ⟨x,hx,least⟩ := compact.exists_isLeast ⟨b,⟨ab.le,le_rfl⟩,bad⟩
    have within : ∀ t ∈ Icc a x, t ∈ Ioc 0 R :=
      fun _ ht => ⟨ha.trans_le ht.1,ht.2.trans (hx.1.2.trans hb.2)⟩
    have prev : ∀ t ∈ Ioo 0 x, 0 < y t := by
      intro t ht
      rcases le_or_gt t a with hta|hta
      · exact good t ⟨ht.1,hta⟩
      exact lt_of_not_ge fun dead =>
        ht.2.not_ge (least ⟨⟨hta.le,ht.2.le.trans hx.1.2⟩,dead⟩)
    have sub' : uIcc a x ⊆ uIcc 0 R := by
      rw [uIcc_of_le hx.1.1,uIcc_of_le hR.le]
      exact Icc_subset_Icc ha.le (hx.1.2.trans hb.2)
    have inv : AbsolutelyContinuousOnInterval (fun t => (z t)⁻¹) a x := by
      apply ac_comp (convex_Ioi (0:ℝ)) _ (s.ac.mono sub')
      · rw [uIcc_of_le hx.1.1]
        exact fun t ht => hz t (within t ht)
      · exact contDiffOn_id.inv (fun t ht => ne_of_gt ht)
    let ratio := fun t => y t * (z t)⁻¹
    have ac : AbsolutelyContinuousOnInterval ratio a x := (e.ac.mono sub').fun_mul inv
    have rate : ∀ᵐ t : ℝ, t ∈ Icc a x → 0 * ratio t ≤ deriv ratio t := by
      filter_upwards [s.rates,e.rates] with t hs he ht
      have live := within t ht
      have hzt := hz t live
      have hpt := hp t live
      have hwt := wr live (fun j hj => prev j ⟨hj.1,hj.2.trans_le ht.2⟩)
      have id : deriv ratio t = (z t*F t-y t*J t)/(p t*z t^2) := by
        change deriv (fun u => y u * z⁻¹ u) t = _
        rw [((he live).1.fun_mul ((hs live).1.inv hzt.ne')).deriv,Pi.inv_apply]
        field_simp
        ring
      rw [zero_mul,id]
      exact div_nonneg hwt (by positivity)
    have hax : 0 < ratio a := mul_pos (good _ ⟨ha,le_rfl⟩) (inv_pos.mpr
      (hz _ (within a ⟨le_rfl,hx.1.1⟩)))
    have hr := Propagation.positive_of_ae_rate (k := fun _ => 0)
      hx.1.1 ac intervalIntegrable_const rate hax
    exact (pos_of_mul_pos_left hr (inv_pos.mpr (hz _ (within x ⟨hx.1.1,le_rfl⟩))).le).not_ge hx.2
  have h := wr ⟨hR,le_rfl⟩ (fun t ht => pos t ⟨ht.1,ht.2.le⟩)
  rw [free,mul_zero,zero_sub] at h
  exact (neg_lt_zero.mpr (mul_pos (pos _ ⟨hR,le_rfl⟩) hj)).not_ge h

end TidalGravity.Radial
