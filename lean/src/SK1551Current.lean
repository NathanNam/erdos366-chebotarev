import SK1543End
import SK1550End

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal Finset
set_option maxHeartbeats 5600000
set_option maxRecDepth 18000

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
   (q : Array1497Wide d p₀ t W) (i : Move1493Wide d G cap)
   (z : Fin q.p.A × Fin (Count d))

def coefficient1551 (x : Fin q.p.A × Alphabet d) : 𝓞 E :=
  q.p.mix z.1 x.1 * i.M z.2 x.2

omit [IsGalois ℚ E] in
theorem current1551 :
    ∀ᶠ G : ℕ in atTop, ∀ p : ℕ, p.Prime → (G:ℝ)^6 ≤ Real.log p →
    ∀ {cap W : ℝ} (t : List (Move1493Wide d G cap)) (q : Array1497Wide d p₀ t W)
      (i : Move1493Wide d G cap) (z : Fin q.p.A × Fin (Count d))
      (g : Gal(E/ℚ)) (u : ℝ) (a : ℕ), z.2 ∈ pivots (jetSubspace d i.M 1 g u a) →
    ∃ (D : 𝓞 E) (k : ℕ) (f : Fin k → Fin q.p.A × Fin (Count d)) (w : Fin k → 𝓞 E),
      k ≤ Count d ∧ (∀ (v : PPlace E p) (τ : Gal(E/ℚ)), v.val.abv (τ (D:E)) = 1) ∧
      (∀ l, rank1543 d p₀ t q (f l) < rank1543 d p₀ t q z) ∧
      ∀ x : Fin q.p.A × Alphabet d, ¬active185 d g u a x.2 →
        D * coefficient1551 d p₀ t q i z x = ∑ l, w l * coefficient1551 d p₀ t q i (f l) x := by
  filter_upwards [localPivot1550 d] with G step p hp hb cap W t q i z g u a pivot
  obtain ⟨D,k,f,w,hk,_,hf,_,unit,eq⟩ := step p hp hb i.M i.size g u a z.2 pivot
  refine ⟨D,k,fun l => (z.1,f l),w,hk,unit,?_,?_⟩
  · intro l
    exact ⟨⟨le_rfl,(hf l).le⟩,fun he => (hf l).not_ge he.2⟩
  · intro x hx
    have e := congrArg (q.p.mix z.1 x.1 * ·) (eq x.2 hx)
    rw [Finset.mul_sum] at e
    simp only [coefficient1551]
    calc
      _ = q.p.mix z.1 x.1 * (D * i.M z.2 x.2) := by ring
      _ = _ := e.trans (Finset.sum_congr rfl fun l _ => by ring)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.coefficient1551
#print axioms Erdos366.Skeleton.Neutral.current1551
