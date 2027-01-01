import SK375Layout

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Global366.SlotEnergy.Component
open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

open Global366.SlotEnergy.Component.Splice Global366.SlotEnergy.Component.Splice.Cross
open Census Masked LiftChain NumberField Finset Interlace
variable {K : Type} [Field K] [NumberField K] {M j : ℕ}
variable {a b c f : K} {T : Slots K M} {B : Axis T → Net.System K n}

theorem certify377 (D : Fit T B j) (hD : consecutive375 T D.r) (hd : a*f-b*c=1)
    {Y : ∀ q, (K →ₐ[ℚ] ℂ) → Matrix (Coord n (B q).S) (Coord n (B q).S) ℂ}
    (h : ∀ q, Realized (B q) (spec T (rep q)) a b c f (Y q))
    (hb : ∀ τ, (∑ q, Inputs.idealHS2 (fun ρ i a => Y q ρ i a) τ) ≤
      (Fintype.card (Aut K):ℝ) * (Cross.coeff K j * (n:ℝ))^2) :
    ∃ C : Certified T a b n j, (C.F 0).c = c ∧ (C.F 0).d = f ∧ ∀ l, consecutive375 T (C.F l).r := by
  choose F hF hl hc using fun q => (h q).2.2
  let E := fun q => Join.columns (D.e q) n
  refine ⟨⟨⟨fun l => Masked.compactPlan D hd (fun q => hF q l),
    fun ρ => Masked.assemble E D.a (fun q i a => Y q ρ i a),fun _ => rfl,fun _ => rfl,?_,?_⟩,
    assembled_cuts D (Y:=Y) hc⟩,rfl,rfl,fun _ => hD⟩
  · exact fun τ i a => assemble_limit E D.a τ (F:=fun l q => F q l)
      (Y:=fun q i a => Y q τ i a) (fun q => hl q τ) i a
  · intro τ
    rw [assemble_hs E D.a (fun _ _ => rfl) (fun q ρ i a => Y q ρ i a) τ,
      Masked.factor,pow_one,mul_assoc,mul_pow,Real.sq_sqrt (by positivity)]
    exact hb τ



end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.certify377
