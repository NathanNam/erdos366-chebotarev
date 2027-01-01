import SK328Auto
import SK327End
import SK324End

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


open Erdos366.Skeleton.ShortRows Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Read366 Station
set_option maxHeartbeats 7000000
variable {M : ℕ}

variable {j k : ℕ}

/-- The residual tests involve only early, non-label-only rows,
and only multipliers still outside the two proved transports. -/
def exceptional328 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F], Imaginary F →
  ∀ x y : F, Nonrational x y →
  ∀ A : ℤ, A ≤ -(2^60) → ∀ Z u : F, Z^2+Z+1=0 → FullPoly (A:F) u=0 →
    x/y = (1-u)/(Z-Z^2*u) →
  ∀ (M : ℕ) (T : Slots F M) (j k n : ℕ), 0 < j → 0 < k → 0 < n → Even n →
  ∀ X : ℝ, 192 ≤ X →
  ∀ (p : Presentation x y (Incoming (Supply T n j) (Move F n j) k)
      (Remaining (Supply T n j) (Move F n j) k)
      (Leaves (dyad (2*n)) (tailDepth (dyad (2*n)))) n)
    (hp : p.Regular), p.WithinBudget → p.scalar = (fixedBatch T n j).scalar k X →
  ∀ b : Stage p, inputs p b → ∀ i σ,
    (∃ t : Fin (2*k), i.2 = some t ∧ t.val < k) →
    ¬ LabelProfile T (p.scalar i) →
    ¬ matches304 p p.mesh i σ (chosen278 p b.family p.mesh (partition184 p hp) i) →
    ∀ h : Gal(F/ℚ), singled323 T (p.scalar i) h →
    (¬ ∃ r : Gal(F/ℚ), σ*h⁻¹ = r*(chosen278 p b.family p.mesh (partition184 p hp) i*h⁻¹)*r⁻¹) →
    ∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      runs276 (fun t => 0 < t ∧ element249 p.mesh (port249 p p.mesh i σ) η (Real.exp δ) t)

theorem fromMarked328 (hr : markedScalars314) : exceptional328 := by
  intro F _ _ _ hi a b hx A hA Z u hz hu ha M T j k n _ _ hn he X _ p hp hb _ s hs
    i σ _ _ hm _ _ _
  have hpack : HasPacket a b :=
    ⟨n,hn,he,_,_,_,inferInstance,inferInstance,inferInstance,p,hp,hb⟩
  exact hr F hi a b hx hpack A hA Z u hz hu ha n hn he _ _ _ p hp s hs i σ hm

theorem marked328 (hr : exceptional328) : marked319 := by
  intro F _ _ _ hi a b hx A hA Z u hz hu ha
  obtain ⟨K,fK,nK,gK,aK,iK,hi',M,T,j,k,n,hj,hk,hn,he,X,hX,p,hp,hb,hw⟩ :=
    concrete327 F hi a b hx.1
  have hZ : (incl F K Z)^2 + incl F K Z + 1 = 0 := by
    simpa using congrArg (incl F K) hz
  have hU : FullPoly (A:K) (incl F K u) = 0 := by
    simpa [FullPoly,map_ofNat] using congrArg (incl F K) hu
  have hh := hr K hi' _ _ (nonrational_lift K hx) A hA _ _ hZ hU
    (by simpa using congrArg (incl F K) ha) M T j k n hj hk hn he X hX p hp hb hw
  refine ⟨K,fK,nK,gK,aK,iK,hi',n,hn,he,_,_,_,inferInstance,inferInstance,inferInstance,p,hp,hb,?_⟩
  intro s hs i σ hm η hη
  by_cases hl : LabelProfile T (p.scalar i)
  · exact automatic328 p T s.family hp i hl σ hη
  have hshape : LabelProfile T (p.scalar i) ∨
      ((∃ t : Fin (2*k), i.2 = some t ∧ t.val < k) ∧
      ∃ h, singled323 T (p.scalar i) h) := by
    rw [hw]
    exact shape323 T (Clock.all K n j) (dyad_bounds (2*n)).2.1 X hk i
  obtain ⟨ht,h,hq⟩ := hshape.resolve_left hl
  by_cases hc : ∃ r : Gal(K/ℚ), σ*h⁻¹ =
      r*(chosen278 p s.family p.mesh (partition184 p hp) i*h⁻¹)*r⁻¹
  · exact good324 p T p.mesh i h σ s.family (partition184 p hp) hq hc hη
  exact hh s hs i σ ht hl hm h hq hc η hη

theorem upward4Exceptional (hc : selected74) (hr : exceptional328) (ho : EachStage (@Old))
    (scan : Erdos366Paper.HypothesisB) : Erdos366Paper.NoSolution :=
  upward4Packet hc (marked328 hr) ho scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.exceptional328
#print axioms Erdos366.Skeleton.Neutral.fromMarked328
#print axioms Erdos366.Skeleton.Neutral.marked328
#print axioms Erdos366.Skeleton.Neutral.upward4Exceptional
