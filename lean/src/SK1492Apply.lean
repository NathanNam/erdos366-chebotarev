import SK1492Insert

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


open scoped BigOperators
open Finset WindowPrice Profile Gauss ScaledModel Erdos366.Chain Erdos366.Register Erdos366.Noise
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 5400000
set_option maxRecDepth 32000
variable {K X : Type} [Field K] [NumberField K] {A : Env X}

variable (p : Plan d G)
    (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap E (AlgebraicClosure E)) (embedding196 E)))
    (v₀ : FinPlace E) (sys : WindowPrice.System E)

theorem apply1492 (hi : Imaginary E) (h₁ : stepOne1492 d p)
    (h₂ : stepTwo1492 D₀ Z₀ v₀ sys) : groupedAt175 d p sys := by
  intro B hB J _ W I H V ht he T T' F hc
  obtain ⟨b,b',hb,hb',ha,hd,hfee⟩ := h₁ B hB J W I H V ht he F hc
  have hT : IsTotallyComplex E := ⟨fun v => ⟨v.embedding, hi v.embedding, v.mk_embedding⟩⟩
  have h := insert1492 D₀ Z₀ v₀ sys hT h₂ T T' b b' p.pos F hb hb' ha hd
  rw [(billing1492 d p b _ hfee).2] at h
  exact h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.apply1492
