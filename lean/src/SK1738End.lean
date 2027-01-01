import SK1718End
import SK1701End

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
open Erdos366.QuotientTerm Erdos366.SingleRuns Erdos366.Paths
open Finset
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 1500000
set_option maxRecDepth 19000
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀
local notation "F₀" => Alphabet d ⊕ Y₀
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀

theorem budget1738 (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes) (H : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ G : ℕ in atTop, ∀ (sys : WindowPrice.System E)
      (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
      (current : ↥(D₀).positiveMass → Labels E L)
      (r : Run1530 D₀ sys p₀ pr H Z₀ C shape current G)
      (t : List (Move1493Wide D₀ G H)) (j₀ : Fin (G^2)) (l : ℕ)
      (M : Fin (G^2) → Rows d) (q : Fin (G^2) → Fin (Count d) → ℕ)
      (h : Fin (Count d) → ℝ)
      (f : Fin (G^2) → Gal(E/ℚ) → Fin d.mesh.N → Fin (Fintype.card L) → U₀ → ℝ)
      (w : ∀ j i, PPlace E (q j i) → U₀ → ℝ)
      (W : (Fin (G^2) × Fin d.mesh.N) → Band)
      (hq : Function.Injective (fun u : Fin (G^2) × Fin (Count d) => q u.1 u.2)),
      (∀ j g m a, (∑ z, f j g m a z) =
        (∑ i ∈ pivots (jetSubspace d (M j) 1 g (middle1567 d m) (a.val+1)), (H-h i))/2) →
      (∀ j, (∑ z, ∑ i, ∑ v : PPlace E (q j i),
        w j i v z / (G:ℝ)^2 * Real.log (Nat.card (rf186 v.val))) =
        (∑ i, (H-h i) * (Module.finrank ℚ E : ℝ) * Real.log (q j i))/2/(G:ℝ)^2) →
      (∀ j m, (W (j,m)).len = (piece1567 d m).len) →
    ∃ s : residueSlots1672 E (aux1680 q) → U₀ → ℝ,
      (∀ j i v, s (reindex1686 q E hq ⟨j,i,v⟩) = w j i v) ∧
      let a := schedule1530 D₀ sys p₀ pr H Z₀ C shape current r t j₀
      let v := restrictTo D₀ a.p (reduced1633 d Y₀)
      let e := ∑ _ : Fin a.p.A × U₀, phase1503 E r.tree G
      let ε := ∑ _ : Fin a.p.A × F₀, phase1503 E r.tree G
      let b := H/(2*(G:ℝ)^2)
      let z := (Module.finrank ℚ E:ℝ)*((G:ℝ)^(1/8:ℝ)+Real.log 2+7)
      let savings := fun c : U₀ =>
        (∑ g, ∑ y : Fin (G^2) × Fin d.mesh.N, ∑ i, (W y).len *
          pad1693 (fun k => f y.1 g y.2 k c / (G:ℝ)^2) i) +
        ∑ x, s x c / (G:ℝ)^2 * Real.log (Nat.card (rf186 x.2.val))
      let u := fun i : cells229 v U₀ =>
        a.p.out.mass*(b * ((asFactors1497Wide D₀ p₀ pr t a).width l i.1.1 +
          (Module.finrank ℚ E:ℝ) * Real.log (factors (scaledMass D₀) (reserveDepth D₀ p₀ G)
            (reduced1633 d Y₀ i.1.2)) + z) - savings i.1.2)
      ((∑ i, u i)+(e+e)+ε)/normalizer v ≤
        b * shiftSlope187 v pr l (Fintype.card (Current d)) (reserveDepth d p₀ G) -
          ((∑ j, delta1614 d (M j) (q j) H h)/(G:ℝ)^2 - η)/2 := by
  filter_upwards [budget1718 d p₀ pr H hη] with G bill sys Z₀ C shape current r t j₀ l M q h f w W hq hf hr hW
  obtain ⟨s, hs, total⟩ := aggregate1701 d M q H h f w ((G:ℝ)^2) W hq hf hr hW
  refine ⟨s, hs, ?_⟩
  intro a v e ε b z savings u
  exact bill l (asFactors1497Wide D₀ p₀ pr t a) e ε (∑ j, delta1614 d (M j) (q j) H h)
    savings total (phase1655 D₀ sys p₀ pr H Z₀ C shape current r t j₀ (reduced1633 d Y₀))
    (phase1655 D₀ sys p₀ pr H Z₀ C shape current r t j₀ (spare1595 d Y₀))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.budget1738
