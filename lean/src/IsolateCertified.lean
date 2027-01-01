import IsolateCuts

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census
open Masked LiftChain
variable {x y c d ζ u : K} {T : Slots K M} {B : Axis T → Net.System K n}

/-- One family simultaneously supplies grades, entrywise convergence, the
weighted norm estimate and all normalized compact active minors. -/
structure Certified (T : Slots K M) (x y : K) (n j : ℕ)
    extends Compact T x y n j (Masked.factor K j) 1 where
  units : Cuts x y (F 0).c (F 0).d T n j X

theorem certify (D : Fit T B j) (hd : x*d-y*c=1)
    {Y : ∀ q, (K →ₐ[ℚ] ℂ) → Matrix (Coord n (B q).S) (Coord n (B q).S) ℂ}
    (h : ∀ q, Realized (B q) (spec T (rep q)) x y c d (Y q))
    (hb : ∀ τ, (∑ q, Inputs.idealHS2 (fun ρ i a => Y q ρ i a) τ) ≤
      (Fintype.card (Aut K):ℝ) * (Cross.coeff K j * (n:ℝ))^2) :
    ∃ C : Certified T x y n j, (C.F 0).c = c ∧ (C.F 0).d = d := by
  choose F hF hl hc using fun q => (h q).2.2
  let E := fun q => Join.columns (D.e q) n
  refine ⟨⟨⟨fun l => Masked.compactPlan D hd (fun q => hF q l),
    fun ρ => Masked.assemble E D.a (fun q i a => Y q ρ i a),fun _ => rfl,fun _ => rfl,?_,?_⟩,
    assembled_cuts D (Y:=Y) hc⟩,rfl,rfl⟩
  · exact fun τ i a => assemble_limit E D.a τ (F:=fun l q => F q l)
      (Y:=fun q i a => Y q τ i a) (fun q => hl q τ) i a
  · intro τ
    rw [assemble_hs E D.a (fun _ _ => rfl) (fun q ρ i a => Y q ρ i a) τ,
      Masked.factor,pow_one,mul_assoc,mul_pow,Real.sq_sqrt (by positivity)]
    exact hb τ

theorem certified (T : Slots K M) (hz : ζ^2+ζ+1=0) (hu : u ≠ 0) (σ : K →+* ℂ)
    (d₀ : Listing (Aut K)) (he : Even n) (hn : 1 ≤ n) (hj : 0 < j) :
    ∃ C : Certified T (1-u) (ζ-ζ^2*u) n j,
      (C.F 0).c = (1+2*ζ)/3 ∧ (C.F 0).d = (1-ζ)/3 := by
  obtain ⟨t,_,ht⟩ := Masked.clusters T hz hu σ he hn
  obtain ⟨r,h,_,hb⟩ := ht d₀ j hj
  obtain ⟨D⟩ := fit_masks T hz u t d₀ he hj
  exact certify D (Net.companion u hz)
    (Y:=fun q => Ortho.limitRows (Masked.block T ζ u t n j d₀ q) (r q)) h hb

end Census
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.certify
#print axioms Census.certified
