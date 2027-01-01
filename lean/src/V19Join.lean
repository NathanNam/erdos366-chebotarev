import V19Exact

namespace Erdos366.FiniteImage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer

variable {S M N : Type} [CommRing S] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N]

/-- Inside the old space of corrections only the kernel of the new
readings remains. The lost directions are precisely their image. -/
def lost (V : Submodule S M) (f : M →ₗ[S] N) :
    (V.map f) ≃ₗ[S] (V.map (V ⊓ LinearMap.ker f).mkQ) := by
  let W := V ⊓ LinearMap.ker f
  let g := f.comp V.subtype
  let h := W.mkQ.comp V.subtype
  have hk : LinearMap.ker g = LinearMap.ker h := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    change f x.val = 0 ↔ W.mkQ x.val = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨fun hx => ⟨x.property,hx⟩,fun hx => hx.2⟩
  have e := (g.quotKerEquivRange.symm.trans
    (Submodule.quotEquivOfEq _ _ hk)).trans h.quotKerEquivRange
  dsimp only [g,h] at e
  rw [LinearMap.range_comp,LinearMap.range_comp,Submodule.range_subtype] at e
  exact e

theorem correction_length {p : Nat.Primes} [Algebra (prism p).A S]
    [Module.Finite (prism p).A S] (V : Submodule S M) (f : M →ₗ[S] N)
    {r c : ℝ} (h : RRefined (prism p) (algebraMap (prism p).A S) M r)
    (hV : V.FG) (hi : RRefined (prism p) (algebraMap (prism p).A S) (V.map f) c) :
    (∃ b, RRefined (prism p) (algebraMap (prism p).A S) (M ⧸ (V ⊓ LinearMap.ker f)) b) ∧
    aLength p S (M ⧸ (V ⊓ LinearMap.ker f)) - aLength p S (M ⧸ V) =
      aLength p S (V.map f) := by
  obtain ⟨_,d,_,hd,_⟩ := cut_parts h V hV
  let W := V ⊓ LinearMap.ker f
  let U := V.map W.mkQ
  have hc := lift_series (lost V f) hi
  have hq := lift_series (Submodule.quotientQuotientEquivQuotient W V inf_le_left).symm hd
  have ht := rrefined_exact (prism p) (algebraMap (prism p).A S)
    U.subtype U.mkQ U.subtype_injective (by simp) U.mkQ_surjective (c:=c) (d:=d) hc hq
  exact ⟨⟨_,ht⟩,by rw [series_value ht,series_value hd,series_value hi,add_mul,add_sub_cancel_right]⟩

end
end Erdos366.FiniteImage
