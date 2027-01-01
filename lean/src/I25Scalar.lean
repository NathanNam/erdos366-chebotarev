import I25Frac

namespace Erdos366.Prices.Interp
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A B ν : Type} [Field A] [Field B] {a : Arena A B} {p : PriceAt B}

theorem scalar_log (p : PriceAt B) (L : Layout Plane Unit) {c : B} (hc : c ≠ 0) :
    p.price.real L (fun _ => c) = Real.log (p.av c) := by
  have hn : (fun _ : Unit => c) ≠ 0 := fun h => hc (congrFun h ())
  apply WithBot.coe_injective
  rw [← p.price.val_eq_real L hn, p.price.val_const, logBot, ite_eq_right (p.av.pos hc).ne']

variable [Finite ν]

/-- At a single site the width vanishes, so the lower coefficient bound
retains no cardinality loss. This rules out scalar cancellation. -/
theorem monomial_le (hg : Good a p) (w : ν → ℝ) (T : MvPolynomial ν A)
    (ht : T ≠ 0) (d : ν →₀ ℕ) (hd : d ∈ T.support) :
    p.av (a.emb (T.coeff d)) * Real.exp (-(wt d w)) ≤ p.av (a.eval w T) := by
  let L := Layout.atom (0 : Plane) Unit
  have hL : L.supp ⊆ ({0} : Finset Plane) := by
    simpa only [Finset.coe_singleton] using Layout.supp_atom (0 : Plane) Unit
  have hc := MvPolynomial.mem_support_iff.mp hd
  have hn : coeff (fun _ : Unit => T) d ≠ 0 := fun h => hc (congrFun h ())
  have he := hg.lower w (Finset.singleton_nonempty _) hL
    (D := T.support) (fun _ => le_rfl) hn
  have hc' := (map_ne_zero_iff a.emb a.emb.injective).mpr hc
  have ht' := (map_ne_zero_iff (a.eval w) (hg.inj w)).mpr ht
  change p.price.real L (fun _ => a.emb (T.coeff d)) - wt d w ≤
    p.price.real L (fun _ => a.eval w T) + _ at he
  rw [scalar_log p L hc', scalar_log p L ht', p.price.width_singleton, zero_mul, add_zero] at he
  have h := Real.exp_le_exp.mpr he
  rwa [sub_eq_add_neg, Real.exp_add, Real.exp_log (p.av.pos hc'),
    Real.exp_log (p.av.pos ht')] at h

/-- The absolute value on the fraction field restricts to the weighted
Gauss absolute value on nonzero polynomials. -/
theorem gauss_av (hg : Good a p) (w : ν → ℝ) (T : MvPolynomial ν A) (ht : T ≠ 0) :
    fracAV hg w (algebraMap (MvPolynomial ν A) (FractionRing (MvPolynomial ν A)) T) =
      T.support.sup' (MvPolynomial.support_nonempty.mpr ht)
        (fun d => p.av (a.emb (T.coeff d)) * Real.exp (-(wt d w))) := by
  have hs := MvPolynomial.support_nonempty.mpr ht
  rw [frac_av]
  apply le_antisymm _ (Finset.sup'_le hs _ (monomial_le hg w T ht))
  have ha : a.eval w T =
      ∑ d : T.support, mon d.val (a.x w) * a.emb (T.coeff d.val) :=
    expand (P := T) (D := T.support) le_rfl a.emb (a.x w)
  have : Nonempty T.support := hs.to_subtype
  rw [ha]
  refine (p.price.ultra.apply_sum_le_sup Finset.univ_nonempty).trans
    (Finset.sup'_le _ _ ?_)
  intro d _
  rw [map_mul, mon_radius (f := p.av) (w := -w) (hg.generic.av_x w), map_neg, mul_comm]
  exact Finset.le_sup' (fun e => p.av (a.emb (T.coeff e)) * Real.exp (-(wt e w))) d.property

end
end Erdos366.Prices.Interp
