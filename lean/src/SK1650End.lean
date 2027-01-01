import SK1649End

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
set_option maxHeartbeats 2250000
set_option maxRecDepth 18500

open Global366.GainLink.Packet
local notation "Y₀" => Extra (Padded d)

open Erdos366.QuotientTerm
local notation "D₀" => blank1593 d Y₀
local notation "F₀" => Alphabet d ⊕ Y₀

theorem comparison1650 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L)
    (hp : splitSequence E pr p₀) (hc : 0 < cap) (rep : Erdos366.PacketCosts.Represents sys Z)
    (hC : 1 ≤ C) (K : ℝ)
    (f : ∀ G : ℕ, Fin (G^2) → Plan D₀ G)
    (live : ∀ᶠ G : ℕ in atTop, ∃ (r : Run1530 D₀ sys p₀ pr cap Z C shape current G)
       (t : List (Move1493Wide D₀ G cap)), sharpRun1552 D₀ sys p₀ pr cap Z C shape current K r ∧
        t.length < G ∧ ∀ j, f G j = (schedule1530 D₀ sys p₀ pr cap Z C shape current r t j).p)
    (upper : candidateUpper1529 D₀ sys p₀ pr cap (fun G j => XZ D₀ (f G j))) :
    let N := Count d
    ∃ (bound : ℝ) (err : ℕ → ℝ), 0 < bound ∧ Tendsto err atTop (𝓝 0) ∧
      let B := max 5 bound
      ∀ (h : Fin N → ℝ), StrictAnti h → (∀ i, 0 < h i ∧ h i < cap) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ G : ℕ in atTop,
      ∀ M : Fin (G^2) → Rows d, (∀ j, Function.Bijective (M j).mulVec ∧
        boundedEntries (M j) (exp ((G:ℝ)^2))) →
      ∀ q : Fin (G^2) → Fin N → ℕ, (∀ j, admissiblePrimes E G (q j)) →
      ∃ (R : Fin (G^2) → Matrix (Fin N) (Fin N) (𝓞 E))
        (U : Fin (G^2) → Matrix (Fin N) Y₀ (𝓞 E))
        (T : Fin (G^2) → Matrix (Fin N ⊕ Y₀) F₀ (𝓞 E)),
        (∀ j, retained1594 G (scaledMass d) (reserveDepth d p₀ G) bound (err G)
          (M j) (q j) (R j) (U j) (T j) ∧
          boundedEntries (R j) (exp (B * (G:ℝ)^3)) ∧ boundedEntries (U j) B ∧
          ∀ p : ℕ, p.Prime → Split E p → (G:ℝ)^6/2 ≤ Real.log p →
          ∀ (g : Gal(E/ℚ)) m, m < d.mesh.N →
          ∀ u ∈ Set.Ioo (d.mesh.z m) (d.mesh.z (m+1)),
          ∀ a : ℕ, 1 ≤ a → a ≤ Fintype.card L → oneLayer d p (M j) (R j) (U j) g u a cap h) ∧
        ∀ (j₀ : Fin (G^2)) (v : FinPlace E),
        (∀ l : ℕ, 1 ≤ l → l ≤ G^40 → ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ W : ScaledModel v κ,
          (∑ j, delta1614 d (M j) (q j) cap h) - (G:ℝ)^2*(ε/2) ≤
            ∑ j, contrast1649 d p₀ pr (f G) j₀ M T cap h W.testPrice l j) →
        -(∑ j, discrepancy d (XZ d (retain1595 d Y₀ (f G j))) sys p₀ pr (M j) h) /
          (G:ℝ)^2 ≤ ε := by
  intro N
  obtain ⟨bound,err,hb,ht,signed⟩ := signed1645 d sys p₀ pr cap hc f upper hp.1
  refine ⟨bound,err,hb,ht,?_⟩
  intro B h ha hh ε he
  have hε : 0 < ε/12 := by positivity
  filter_upwards [signed cap h ha hh hc le_rfl (ε/12) hε,
    three1634 d sys p₀ pr cap Z C shape current hp hc rep hC K f live hc hε,
    eventually_gt_atTop 0] with G hs h₃ hg M hM q hq
  choose R U T data using fun j => hs j (M j) (hM j).1 (hM j).2 (q j) (hq j)
  refine ⟨R,U,T,fun j => ⟨(data j).1,(data j).2.1,(data j).2.2.1,
    (data j).2.2.2.2⟩,?_⟩
  intro j₀ v hhhot
  have hres := recover1649 d sys v p₀ pr (f G) j₀ M T cap h q (ε/2) (ε/12) hg
    (fun j l hl => ⟨(h₃ j l hl).1,(h₃ j l hl).2.1⟩) (fun j => (data j).2.2.2.1) hhhot
  exact hres.trans_eq (by ring)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.comparison1650
