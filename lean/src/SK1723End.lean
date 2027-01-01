import SK1666End
import SK1663End
import SK1567End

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
open scoped NumberField BigOperators
omit [IsGalois ℚ E]
set_option maxHeartbeats 680000
set_option maxRecDepth 18000

variable {D₀ bound err : ℝ} {M : Rows d} {q : Fin (Count d) → ℕ}
    {R : Matrix (Fin (Count d)) (Fin (Count d)) (𝓞 E)} {U : Matrix (Fin (Count d)) (Extra (Padded d)) (𝓞 E)}
    {T : Matrix (Fin (Count d) ⊕ (Extra (Padded d))) (Alphabet d ⊕ (Extra (Padded d))) (𝓞 E)}
    {p : ℕ} {H : ℝ} {h : Fin (Count d) → ℝ}

theorem layers1723 (source : ∀ (g : Gal(E/ℚ)) m, m < d.mesh.N →
      ∀ u ∈ Set.Ioo (d.mesh.z m) (d.mesh.z (m+1)),
      ∀ a : ℕ, 1 ≤ a → a ≤ Fintype.card L → oneLayer d p M R U g u a H h) :
    ∀ (g : Gal(E/ℚ)) (m : Fin d.mesh.N) (a : (Fin (Fintype.card L))),
      oneLayer d p M R U g (middle1567 d m) (a.val+1) H h := by
  intro g m i
  refine source g m.val m.isLt (middle1567 d m) ?_ (i.val+1) (Nat.succ_pos _) i.isLt
  have inc : d.mesh.z m.val < d.mesh.z (m.val+1) := (piece1567 d m).lt
  unfold middle1567
  constructor <;> linarith only [inc]

theorem normalized1723 {s H : ℝ} (hs : 0 ≤ s ∧ s ≤ H/2) (G : ℕ) :
    0 ≤ s/(G:ℝ)^2 ∧ s/(G:ℝ)^2 ≤ H/(2*(G:ℝ)^2) := by
  rw [←div_div]
  exact ⟨div_nonneg hs.1 (sq_nonneg _),div_le_div_of_nonneg_right hs.2 (sq_nonneg _)⟩

theorem simultaneous1723
    (hq : admissiblePrimes E G q)
    (ht : retained1594 G (scaledMass d) D₀ bound err M q R U T)
    (ha : StrictAnti h) (hh : ∀ i, 0 < h i ∧ h i < H)
    (layer : ∀ (g : Gal(E/ℚ)) (m : Fin d.mesh.N) (a : (Fin (Fintype.card L))),
      oneLayer d p M R U g (middle1567 d m) (a.val+1) H h)
    (ord : (Tail (Padded d) (Coord n S) ⊕ Extra (Padded d)) ≃ Fin (Fintype.card (Tail (Padded d) (Coord n S) ⊕ Extra (Padded d)))) :
    let B := appendCols ((R*M).submatrix id (Sum.inr : Tail (Padded d) (Coord n S) → _)) U
    ∃ (b : Gal(E/ℚ) → Fin d.mesh.N → (Fin (Fintype.card L)) → Module.Basis (Fin (Count d)) E (Fin (Count d) → E))
      (w : Gal(E/ℚ) → Fin d.mesh.N → (Fin (Fintype.card L)) → Fin (Count d) → ℝ)
      (f : Gal(E/ℚ) → Fin d.mesh.N → (Fin (Fintype.card L)) → (Tail (Padded d) (Coord n S) ⊕ Extra (Padded d)) → ℝ)
      (b' : ∀ j, ∀ v : PPlace E (q j), Module.Basis (Fin (Count d)) (rf186 v.val) (Fin (Count d) → rf186 v.val))
      (w' : ∀ j, PPlace E (q j) → Fin (Count d) → ℝ)
      (r : ∀ j, PPlace E (q j) → (Tail (Padded d) (Coord n S) ⊕ Extra (Padded d)) → ℝ),
      (∀ g m a i,
        Erdos366.Skeleton.Depths.first (b g m a i) i ∧ h i ≤ w g m a i ∧ w g m a i ≤ H ∧
        b g m a i ∈ forward (jetSubspace (N:=Count d) d M R g (middle1567 d m) (a.val+1)) H h (w g m a i) ∧
        b g m a i ∈ reverse E H h (H-h i) ∧
        0 ≤ (w g m a i-h i)/2 ∧ (w g m a i-h i)/2 ≤ H/2) ∧
      (∀ g m a i, h i < w g m a i → (∀ k, safe p (b g m a i k)) ∧
        forwardUse p (R*M) U (active185 d g (middle1567 d m) (a.val+1)) h (w g m a i) (b g m a i)) ∧
      (∀ g m a, secure1666 p (Matrix.of fun i z => ∑ k, b g m a i k * (B k z : E))
        (fun i => (w g m a i-h i)/2) ord (f g m a)) ∧
      (∀ j, ∀ v : PPlace E (q j), attached1653 (N:=Count d) (X:=Padded d) (Y:=Coord n S) v.val M R U H h j (b' j v) (w' j v)) ∧
      (∀ j, ∀ v : PPlace E (q j), sweepList1663 (N:=Count d) (X:=Padded d) (Y:=Coord n S) v.val M R U H h j (b' j v) (w' j v) ord (r j v)) ∧
      (∀ g m a i, 0 ≤ ((w g m a i-h i)/2)/(G:ℝ)^2 ∧
        ((w g m a i-h i)/2)/(G:ℝ)^2 ≤ H/(2*(G:ℝ)^2)) ∧
      (∀ j v i, 0 ≤ ((w' j v i-h i)/2)/(G:ℝ)^2 ∧
        ((w' j v i-h i)/2)/(G:ℝ)^2 ≤ H/(2*(G:ℝ)^2)) ∧
      (∀ g m a z, 0 ≤ f g m a z/(G:ℝ)^2 ∧ f g m a z/(G:ℝ)^2 ≤ H/(2*(G:ℝ)^2)) ∧
      (∀ j v z, 0 ≤ r j v z/(G:ℝ)^2 ∧ r j v z/(G:ℝ)^2 ≤ H/(2*(G:ℝ)^2)) ∧
      (∀ g m a, (∑ z, f g m a z) =
        (∑ i ∈ pivots (jetSubspace (N:=Count d) d M 1 g (middle1567 d m) (a.val+1)), (H-h i))/2) ∧
      ∀ D : ℝ, (∑ z, ∑ i, ∑ v : PPlace E (q i), r i v z / D * Real.log (Nat.card (rf186 v.val))) =
        (∑ i, (H-h i) * (Module.finrank ℚ E : ℝ) * Real.log (q i))/2/D := by
  intro B
  choose b w jet using fun (g : Gal(E/ℚ)) (m : Fin d.mesh.N) (a : (Fin (Fintype.card L))) =>
    sweep1666 d (M:=M) (R:=R) (U:=U) (T:=T) (p:=p) (g:=g) (a:=a.val+1) (u:=middle1567 d m) (H:=H) (h:=h) hq ht (layer g m a)
  choose f offer using fun (g : Gal(E/ℚ)) (m : Fin d.mesh.N) (a : (Fin (Fintype.card L))) => (jet g m a).2.2 ord
  obtain ⟨b',w',res,all⟩ := sweep1663 (X:=Padded d) (Y:=Coord n S) (M:=M) (R:=R) (U:=U) (T:=T) (a:=scaledMass d) hq ht H h ha hh
  obtain ⟨r,listing,bill⟩ := all ord
  exact ⟨b,w,f,b',w',r,
    fun g m a => (jet g m a).1,
    fun g m a => (jet g m a).2.1,
    fun g m a => (offer g m a).1,
    res,listing,
    fun g m a i => normalized1723 ((jet g m a).1 i).2.2.2.2.2 G,
    fun j v i => normalized1723 ((res j v).1 i).2.2.2.2.2 G,
    fun g m a => (offer g m a).2.1 G,
    fun j v => (listing j v).2.1 G,
    fun g m a => (offer g m a).2.2,
    bill⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.layers1723
#print axioms Erdos366.Skeleton.Neutral.normalized1723
#print axioms Erdos366.Skeleton.Neutral.simultaneous1723
