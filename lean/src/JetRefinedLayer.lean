import JetRefinedStep
import JetRefineScaled

/-! Produce the filtration, including the action of p on a layer. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Nat.Primes} {F : Fontaine p} {S ι : Type} [CommRing S] {m : ℕ}
namespace Table
variable (B : Table F S ι m) [DecidableEq ι]

theorem refined_layer (k : ι → ℕ) (i : ι) (h : IsLeast (B.values k i) (sInf (B.values k i))) :
    RRefined F B.up (B.Layer k i)
      (B.discount i * (sInf (B.values k i) + ord p ((B.pt i).θ (B.den i)))) := by
  obtain ⟨z,hz,hz1,he,hn⟩ := B.norm_pivot k i h
  rw [← he]
  let _ : Module F.A (B.Layer k i) := Module.compHom _ B.up
  let q := (LinearMap.range (B.pivotMap k i)).mkQ
  let l := Jet.mk (B.pt i).ξ 1
  have action (a : F.A) : a • q (l 1) = q (l (B.up a)) := by
    change B.up a • q (l 1) = _
    rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
  refine refine_scaled F (B.Layer k i) (q (l 1)) (B.slot i) hz hz1 ?_ ?_ ?_
  · intro x
    obtain ⟨y,rfl⟩ := (LinearMap.range (B.pivotMap k i)).mkQ_surjective x
    obtain ⟨a,rfl⟩ := mk_surj (B.pt i).ξ 1 y
    refine ⟨F.br (B.slot i) ((B.pt i).θ a), F.br_mem .., ?_⟩
    rw [action]
    apply congrArg q
    rw [mk_eq_iff, B.restrict, F.br_spec _ ((B.pt i).small a)]
  · intro a _ _
    rw [action, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (hn (B.up a)).trans (by rw [B.restrict])

  · rw [action, action]
    apply congrArg q
    rw [mk_eq_iff, B.restrict, B.restrict, map_natCast,
      F.br_spec _ (IsUltrametricDist.norm_natCast_le_one _ _)]

variable [Fintype ι]

theorem filtered_volume (k : ι → ℕ) (L : List ι) (hc : ∀ j, L.count j = k j)
    (h : B.Attained 0 L) :
    RRefined F B.up (B.Q k) (B.volume k + B.denCost k) ∧
    ∀ r, RRefined F B.up (B.Q k) r → r - B.denCost k = B.cost 0 L := by
  rw [B.volume_eq_cost k L hc h]
  refine ⟨B.refined_quotient B.refined_layer k L hc h, ?_⟩
  intro r hr
  rw [← RSize.eq_length F B.up (rrefined_sized F B.up hr)]
  exact B.volume_eq_cost k L hc h

#print axioms refined_layer
#print axioms filtered_volume
end Table
end
end Global366.Jet
