import SK1666Offers
import SK1543End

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
open Finset
omit [IsGalois ℚ E]
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

theorem pivot1666 {N : ℕ} (M : Matrix (Fin N) (Alphabet d) (𝓞 E))
    (R : Matrix (Fin N) (Fin N) (𝓞 E))
    (ht : ∀ i j, i < j → R i j = 0) (hn : ∀ i, (R i i : E) ≠ 0)
    (g : Gal(E/ℚ)) (u : ℝ) (a : ℕ) :
    pivots (jetSubspace d M R g u a) = pivots (jetSubspace d M 1 g u a) := by
  rw [jets185,jets185,Matrix.one_mul,
    ← throughMark1666 R ht hn M (active185 d g u a),throughPivots1666 R ht hn]

theorem sweep1666 {D₀ bound err : ℝ} {M : Rows d} {q : Fin (Count d) → ℕ}
    {R : Matrix (Fin (Count d)) (Fin (Count d)) (𝓞 E)}
    {U : Matrix (Fin (Count d)) (Extra (Padded d)) (𝓞 E)}
    {T : Matrix (Fin (Count d) ⊕ Extra (Padded d)) (Alphabet d ⊕ Extra (Padded d)) (𝓞 E)}
    {p a : ℕ} {g : Gal(E/ℚ)} {u H : ℝ} {h : Fin (Count d) → ℝ}
    (hq : admissiblePrimes E G q)
    (ht : retained1594 G (scaledMass d) D₀ bound err M q R U T)
    (layer : oneLayer d p M R U g u a H h) :
    let V := jetSubspace d M R g u a
    let W := R * M
    let B := appendCols (W.submatrix id (Sum.inr : Tail (Padded d) (Coord n S) → _)) U
    ∃ (b : Module.Basis (Fin (Count d)) E (Fin (Count d) → E)) (w : Fin (Count d) → ℝ),
      (∀ i, Erdos366.Skeleton.Depths.first (b i) i ∧ h i ≤ w i ∧ w i ≤ H ∧
        b i ∈ forward V H h (w i) ∧ b i ∈ reverse E H h (H - h i) ∧
        0 ≤ (w i - h i)/2 ∧ (w i - h i)/2 ≤ H/2) ∧
      (∀ i, h i < w i → (∀ j, safe p (b i j)) ∧
        forwardUse p W U (active185 d g u a) h (w i) (b i)) ∧
      let r := Matrix.of fun i c => ∑ j, b i j * (B j c : E)
      let gain := fun i => (w i - h i)/2
      ∀ ord, ∃ f, secure1666 p r gain ord f ∧
        (∀ G' : ℕ, ∀ z, 0 ≤ f z / (G':ℝ)^2 ∧ f z / (G':ℝ)^2 ≤ H / (2 * (G':ℝ)^2)) ∧
        (∑ z, f z) = (∑ j ∈ pivots (jetSubspace d M 1 g u a), (H - h j))/2 := by
  intro V W B
  obtain ⟨b,w,hb,total,use,sweep⟩ := layer
  have hn (i : Fin (Count d)) : (R i i : E) ≠ 0 := by
    rw [ht.2.2.1 i,RingOfIntegers.coe_eq_algebraMap,map_natCast]
    exact Nat.cast_ne_zero.mpr (hq.2 i).1.ne_zero
  have hH : 0 ≤ H := by
    have hh := (hb (firstIdx187 d)).2.2.2.2.2
    linarith only [hh.1,hh.2]
  refine ⟨b,w,hb,use,?_⟩
  intro r gain ord
  obtain ⟨f,protect,lim,eq⟩ := offers1666 hH (fun i => (hb i).2.2.2.2.2) ord (sweep ord)
  refine ⟨f,protect,lim,eq.trans ?_⟩
  rw [← pivot1666 d M R ht.2.1 hn]
  exact total

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pivot1666
#print axioms Erdos366.Skeleton.Neutral.sweep1666
