import SK1493Select
import SK203Edge
import SK229End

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
open Global366.GainLink.Packet
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (q r : Factors1493 d pr G) (M : Rows d) (h : Fin (Count d) → ℝ)

def endData1493 (H W R e : ℝ) : Prop :=
  let u : Fin q.p.A × Fin (Count d) → ℝ := fun z => q.p.floor z.1 + h z.2
  (∃ (I : Type) (_ : Fintype I) (a : I → Alphabet d → ℝ)
    (word : Fin q.p.A × Fin (Count d) ≃ (I → Alphabet d)) (z₀ : ℝ),
    Fintype.card I ≤ G ∧ (∀ i j, 0 ≤ a i j ∧ a i j ≤ H) ∧
    ∀ z, u z = z₀ + ∑ i, a i (word z i)) ∧
  ∀ l : Fin (G^40), let w := tariff1493 d q.p p₀ M (q.width (l.val+1))
    (∀ z, w z ≤ W) ∧ edges203 G H R e u
      (value228 (XZ d q.p) sys pr (l.val+1) M (debit228 d q.p id sys pr (l.val+1))) w 0

omit [IsGalois ℚ E] in
theorem endpoint1493 {H W R e : ℝ} (hg : 0 < G)
    (hH : 0 < H) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (he : endData1493 d sys p₀ pr q M h H W R e) :
    |score1493 d sys p₀ pr q M h| ≤ budget203 G H W R e := by
  obtain ⟨⟨I,iI,a,word,z₀,hi,ha,hu⟩,he'⟩ := he
  let u : Fin q.p.A × Fin (Count d) → ℝ := fun z => q.p.floor z.1 + h z.2
  apply levelMeanAbs187 hg
  intro l
  exact point203 hg hH hW hR ⟨I,Alphabet d,Fin q.p.A × Fin (Count d),iI,inferInstance,
    inferInstance,⟨reserveCol187 d⟩,hi,a,word,u,tariff1493 d q.p p₀ M (q.width (l.val+1)),
    z₀,0,_,ha,hu,(he' l).1,monotone228 _ _ _ _ _ _,rfl,(he' l).2⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.endData1493
#print axioms Erdos366.Skeleton.Neutral.endpoint1493
