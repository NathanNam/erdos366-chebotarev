import IsolateNormFit

namespace Global366.SlotEnergy.Component.Splice.Cross.Masked
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
variable {K : Type} [Field K] [NumberField K] {x y c d : K}
open Net

open Tail Tail.Sink Tail.Sink.Exchange Tail.Sink.LiftChain Join
variable {M : ℕ} {T : Slots K M} {B : Axis T → Net.System K n}

def factor (K : Type) [Field K] [NumberField K] (J : ℕ) :=
  Real.sqrt (Fintype.card (Aut K):ℝ) * coeff K J

theorem pack (D : Fit T B J) (hd : x*d-y*c=1)
    {Y : ∀ q, (K →ₐ[ℚ] ℂ) → Matrix (Coord n (B q).S) (Coord n (B q).S) ℂ}
    (h : ∀ q, Realized (B q) (spec T (rep q)) x y c d (Y q))
    (hb : ∀ τ, (∑ q, Inputs.idealHS2 (fun ρ i j => Y q ρ i j) τ) ≤
      (Fintype.card (Aut K):ℝ) * (coeff K J * (n:ℝ))^2) :
    Nonempty (Compact T x y n J (factor K J) 1) := by
  choose F hF hl _hc using fun q => (h q).2.2
  let E := fun q => columns (D.e q) n
  refine ⟨⟨fun l => compactPlan D hd (fun q => hF q l),
    fun ρ => assemble E D.a (fun q i j => Y q ρ i j),fun _ => rfl,fun _ => rfl,?_,?_⟩⟩
  · exact fun τ i j => assemble_limit E D.a τ (F:=fun l q => F q l) (Y:=fun q i j => Y q τ i j) (fun q => hl q τ) i j
  · intro τ
    rw [assemble_hs E D.a (fun _ _ => rfl) (fun q ρ i j => Y q ρ i j) τ,
      factor,pow_one,mul_assoc,mul_pow,Real.sq_sqrt (by positivity)]
    exact hb τ

variable {ζ u : K}

theorem compact_of_fit (T : Slots K M) (hz : ζ^2+ζ+1=0) (hu : u ≠ 0) (σ : K →+* ℂ)
    (d₀ : Listing (Aut K)) (he : Even n) (hn : 1 ≤ n) (hj : 0 < J)
    (hf : ∀ t, Nonempty (Fit T (block T ζ u t n J d₀) J)) :
    Nonempty (Compact T (1-u) (ζ-ζ^2*u) n J (factor K J) 1) := by
  obtain ⟨t,_,ht⟩ := clusters T hz hu σ he hn
  obtain ⟨r,h,_,hb⟩ := ht d₀ J hj
  exact pack (Classical.choice (hf t)) (companion u hz)
    (Y:=fun q => limitRows (block T ζ u t n J d₀ q) (r q)) h hb

end
end Global366.SlotEnergy.Component.Splice.Cross.Masked
open Global366.SlotEnergy.Component.Splice.Cross.Masked
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Masked.pack
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Masked.compact_of_fit
