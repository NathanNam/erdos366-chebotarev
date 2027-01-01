import SK356Samples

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station Finset
set_option maxHeartbeats 1800000
variable {M k r j Z : ℕ} {I J : Type} {X u v : ℝ} (T : Slots E M) (g : Aut E)

variable (Y : Sheet T P (dyad (2*n))) (U : S → S → Prop) (L : P → Coord n S → E)
  (x y c z : E) (f f' : S → Prof E)

variable (A : S → Station E M) (R R' : S → Request E Z) (l : S → Line k)

omit [IsGalois ℚ E] in
theorem entire356 (hn : 0 < n) (hA : ∀ s, (A s).T = T)
    (e : pairs356 T Y f X) (e' : pairs356 T Y f' X)
    (hf : ∀ s, f s = (A s).rows (R s) k (l s) X)
    (hf' : ∀ s, f' s = (A s).rows (R' s) k (l s) X)
    (r : Aut E → Equiv.Perm S) (hr : ∀ g i, U i (r g i))
    (h : ∀ g u s, f' s g u = f (r g s) g u) :
    ∃ w : S → S → ℕ, (∀ b i, w b i ≤ 2 * rate353 E M * n) ∧
      ∀ g τ u, 0 < u → ∀ b < univ.sup (fun i => Y.sourceOrders X i g u),
        norm353 T Y f X L x y c z e g τ u (b+1) ≤
          norm353 T Y f' X (mix354 U w ∘ L) x y c z e' g τ u (b+1) := by
  obtain ⟨w,hw,hh⟩ := finite356 T Y U L x y c z f f' e e' r hr h
  refine ⟨w,hw,fun g τ u hu b hb => ?_⟩
  have hf₁ : f = (fun s => (A s).rows (R s) k (l s) X) := funext hf
  have hf₂ : f' = (fun s => (A s).rows (R' s) k (l s) X) := funext hf'
  subst f f'
  exact extend353 T g hn Y _ _
    (fun g τ u v b => fixed353 T g Y A hA R l L x y c z e τ b)
    (fun g τ u v b => fixed353 T g Y A hA R' l (mix354 U w ∘ L) x y c z e' τ b)
    hh τ hu hb

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.entire356
