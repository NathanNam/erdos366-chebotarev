import SK1492Realize
import SK1492Current
import SK1492PastRows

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

theorem one1492 (p : Plan d G) (hs : currentSeparated d p) : stepOne1492 d p := by
  obtain ⟨U,iU,q,hq,hfee⟩ := currentPacks1492 d p hs ((G:ℝ)^300)
  obtain ⟨I,iI,o,hm,hcost⟩ := pastPacks1492 d p
  rw [← hq] at hm
  intro B hB J _ W C H V _ he T T' F hc
  dsimp only [T,T'] at hc ⊢
  rw [hm] at hc ⊢
  obtain ⟨b,b',hb,hb',ha,hd,hu,hv⟩ := realize1492 q o W C H V he B hB p.κ₀ F hc
  exact ⟨b,b',hb,hb',ha,hd,hu.trans hfee,hv.trans (congrArg (· + _) hcost)⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.one1492
