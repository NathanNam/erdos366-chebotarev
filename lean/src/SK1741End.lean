import SK1740End
import SK1739Sup
import SK1640Projection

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


open Finset Global366.GainLink.Packet
open Erdos366.Skeleton.BasisUse Erdos366.BatchGate Erdos366.RingGate
open Erdos366.Raise Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open scoped BigOperators NumberField
set_option maxHeartbeats 3750000
set_option maxRecDepth 22000
local notation "Y₀" => Extra (Padded d)
local notation "N" => Count d
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀
local notation "D₁" => blank1593 d Y₀
local notation "j₁" => spare1595 d Y₀
local notation "e₁" => Equiv.symm (Equiv.sumAssoc (Padded d) (Tail (Padded d) (Coord n S)) Y₀)
local notation "F₀" => Alphabet d ⊕ Y₀

local notation "L₀" => Fin (Fintype.card L)
variable {v : FinPlace E} {κ H : ℝ} (Z : ScaledModel v κ) (pr : Finset Nat.Primes) (l : ℕ)
  {n₀ r s : ℕ} {D₀ bound err : ℝ} {M : Rows d} {q : Fin (Count d) → ℕ}
  {R : Matrix (Fin (Count d)) (Fin (Count d)) (𝓞 E)}
  {U : Matrix (Fin (Count d)) (Extra (Padded d)) (𝓞 E)}
  {T : Matrix (Fin (Count d) ⊕ Extra (Padded d)) (Alphabet d ⊕ Extra (Padded d)) (𝓞 E)}
  {h : Fin (Count d) → ℝ}

open Erdos366.MixedGate Erdos366.TwoCuts Erdos366.FixedTaps WindowPrice
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

theorem priced1741 (p : Plan D₁ G) (ord : U₀ ≃ Fin (Fintype.card U₀)) (W : Fin d.mesh.N → Band)
    (hm : Function.Injective M.mulVec)
    (hq : admissiblePrimes E G q)
    (ht : retained1594 G (scaledMass d) D₀ bound err M q R U T)
    (ha : StrictAnti h) (hh : ∀ i, 0 < h i ∧ h i < H)
    (layer : ∀ (g : Gal(E/ℚ)) (m : Fin d.mesh.N) (a : L₀),
      oneLayer d v.resPrime.val M R U g (middle1567 d m) (a.val+1) H h)
    (hH : 0 ≤ H) (hκ : 0 < κ) (hn : 1 ≤ n₀)
    (hr : max 1 (Fintype.card L)+n₀-1 ≤ r) (hs : r < s)
    (floor : ∀ α, 0 ≤ p.floor α ∧ p.floor α+H ≤ (G:ℝ)^250 ∧
      p.floor α+H/2+H/(2*(G:ℝ)^2) ≤ p.floor α+H)
    (limit : ∀ m, (W m).hi*(G:ℝ)^250 ≤ Erdos366.Rho.top v.resPrime n₀ r s) 
    (t : Readings E U₀ G) (eq : restrictTo D₁ p (reduced1633 d Y₀) = t) (ε : ℝ) :
    let u := restrictTo D₁ p j₁
    (∃ (L₁ : Read Z.series (fun _ => u.env)) (c a : Family u.Ω),
      L₁.Realizes (fun k => a (Z.series.lab k)) ∧
      (u.background.read Z).Realizes (fun k => c (Z.series.lab k)) ∧
      Covers Z u.env c a ε ∧
      ∀ (Y : Read Z.series (fun _ => u.env)), L₁ ≤ Y → u.markers.read Z ≤ Y →
      ∀ g m (i : L₀) x, active185 d g (middle1567 d m) (i.val+1) x →
      ∀ α b (h₀ : ℝ), 0 ≤ h₀ → h₀ ≤ (G:ℝ)^250 → jet1559 u Z g (i.val+1) r s (W m) h₀
        (signal u α b (ident1615 E F₀ (Sum.inl x))) ≤ Y) →
    let e := index1604 d
    let hf := Sum.elim h (fun _ : Y₀ => H)
    let Y := (middle1638 t pr l (H/2)).read Z
    ∃ (f : Gal(E/ℚ) → Fin d.mesh.N → L₀ → U₀ → ℝ)
      (w : ∀ j, PPlace E (q j) → U₀ → ℝ) (S : Finset (Curve1731 Z t.env)),
      (∀ g m a c, 0 ≤ f g m a c/(G:ℝ)^2 ∧ f g m a c/(G:ℝ)^2 ≤ H/(2*(G:ℝ)^2)) ∧
      (∀ j a c, 0 ≤ w j a c/(G:ℝ)^2 ∧ w j a c/(G:ℝ)^2 ≤ H/(2*(G:ℝ)^2)) ∧
      (∀ g m a, (∑ z, f g m a z) =
        (∑ i ∈ pivots (jetSubspace d M 1 g (middle1567 d m) (a.val+1)), (H-h i))/2) ∧
      ((∑ z, ∑ i, ∑ u : PPlace E (q i), w i u z / (G:ℝ)^2 * Real.log (Nat.card (rf186 u.val))) =
        (∑ i, (H-h i) * (Module.finrank ℚ E : ℝ) * Real.log (q i))/2/(G:ℝ)^2) ∧
      (((middle1638 u pr l (H/2)).read Z).cost +
        ((Y ⊔ univ.sup (fun i : ↥S => i.val.2 i.val.1)).cost - Y.cost) ≤
        (1/2 : ℝ) • (((base u pr l + extension u (pad232 (Equiv.refl F₀) M) hf).read Z).cost +
          ((base u pr l + extension u (T.submatrix e.symm id) (levels1606 d e H h)).read Z).cost)
           + Asymptotic.const Z.U ε) ∧
      (∀ Q ∈ S, regular1731 Z t.env Y Q) ∧
      recovers1735 Z t H ord r s q W f w S := by
  rw [← eq, ← context1640 d p]
  intro u supply e hf Y
  obtain ⟨L₁,c,a,hl,hb,hc,hot⟩ := supply
  obtain ⟨f,w,S₁,bf,bw,sf,sw,good,access⟩ :=
    actual1740 d Z pr l p ord W hq ht ha hh layer hH hκ hn hr hs floor limit L₁
      (fun g m i x hx α b => hot _ le_sup_left
        ((markers1721 u pr l Z (common1616 R U M) hf).trans le_sup_right)
        g m i x hx α b _ (add_nonneg (floor α).1 hH) (floor α).2.1)
  refine ⟨f,w,S₁,bf,bw,sf,sw,?_,fun Q hQ => (good Q hQ).1,access⟩
  rw [supFin1739 (fun i : ↥S₁ => i.val.2 i.val.1)]
  exact batch1724 d pr l p hm hq ht H h ha.antitone (fun i => (hh i).2.le) Z L₁ hl hb hc
    ((fun i : ↥S₁ => i.val.2 i.val.1) ∘ (Fintype.equivFin ↥S₁).symm)
    (fun j => (good _ ((Fintype.equivFin ↥S₁).symm j).property).2)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.priced1741
