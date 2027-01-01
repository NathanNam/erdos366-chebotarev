import SK1594Retain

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


open Erdos366.Skeleton.BasisUse Erdos366.BatchGate Erdos366.RingGate
open Global366.GainLink Global366.RealLocal
open Real
open scoped NumberField BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 18500

omit [IsGalois ℚ E] in
theorem raiseR1594 {N : ℕ} {R : Matrix (Fin N) (Fin N) (𝓞 E)}
    (bound : ℝ) (h : boundedEntries R (exp ((G:ℝ)^3)^5)) :
    boundedEntries R (exp (max 5 bound * (G:ℝ)^3)) := by
  refine weaken185 h ?_
  rw [← exp_nat_mul]
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by simp) (by positivity)

theorem joint1594 (p₀ : ℕ → ℕ)
    (hp : Tendsto (fun G : ℕ => log (p₀ G) / (log G)^3) atTop (𝓝 1)) :
    let N := Fintype.card (Letters (Padded d) (Coord n S))
    ∃ (bound : ℝ) (err : ℕ → ℝ), 0 < bound ∧ Tendsto err atTop (𝓝 0) ∧
    let C := max 5 bound
    ∀ (H : ℝ) (h : Fin N → ℝ), StrictAnti h → (∀ i, 0 < h i ∧ h i < H) →
    ∀ᶠ G : ℕ in atTop,
      ∀ M : Matrix (Fin N) (Letters (Padded d) (Coord n S)) (𝓞 E),
      Function.Bijective M.mulVec → boundedEntries M (exp ((G:ℝ)^2)) →
      ∀ q : Fin N → ℕ, admissiblePrimes E G q →
      ∃ R U T, retained1594 G (scaledMass d) (reserveDepth d p₀ G) bound (err G) M q R U T ∧
        boundedEntries R (exp (C * (G:ℝ)^3)) ∧ boundedEntries U C ∧
        ∀ p : ℕ, p.Prime → Split E p → (G:ℝ)^6/2 ≤ Real.log p →
        ∀ (g : Gal(E/ℚ)) m, m < d.mesh.N →
        ∀ u ∈ Set.Ioo (d.mesh.z m) (d.mesh.z (m+1)),
        ∀ a : ℕ, 1 ≤ a → a ≤ Fintype.card L → oneLayer d p M R U g u a H h := by
  intro N
  obtain ⟨bound,err,hb,lim,frame⟩ := uniform1594 E (Padded d) (Coord n S) (scaledMass d)
    (reserveDepth d p₀) (reserveSmall186 hp _)
  refine ⟨bound,err,hb,lim,?_⟩
  intro C H h ht hi
  have hc : 0 < C := hb.trans_le (le_max_right _ _)
  filter_upwards [frame,actualBasis185 d C H h hc ht hi] with G back layer M hm hw q hq
  obtain ⟨R,U,T,hR⟩ := back M hm hw q hq
  have hr := raiseR1594 bound hR.1
  have hu := weaken185 hR.2.2.2.1 (le_max_right 5 bound)
  refine ⟨R,U,T,hR,hr,hu,?_⟩
  intro p prime sp size
  apply layer p prime sp size M hm hw q hq R U hR.2.1 hR.2.2.1 hr hu
  intro j v
  exact (hR.2.2.2.2.2.2.2.2 j v).1

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.raiseR1594
#print axioms Erdos366.Skeleton.Neutral.joint1594
