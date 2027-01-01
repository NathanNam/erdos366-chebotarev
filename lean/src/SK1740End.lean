import SK1733End
import SK1734End
import SK1735End
import SK1723End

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

theorem actual1740 (p : Plan D₁ G) (ord : U₀ ≃ Fin (Fintype.card U₀)) (W : Fin d.mesh.N → Band)
    (hq : admissiblePrimes E G q)
    (ht : retained1594 G (scaledMass d) D₀ bound err M q R U T)
    (ha : StrictAnti h) (hh : ∀ i, 0 < h i ∧ h i < H)
    (layer : ∀ (g : Gal(E/ℚ)) (m : Fin d.mesh.N) (a : L₀),
      oneLayer d v.resPrime.val M R U g (middle1567 d m) (a.val+1) H h)
    (hH : 0 ≤ H) (hκ : 0 < κ) (hn : 1 ≤ n₀)
    (hr : max 1 (Fintype.card L)+n₀-1 ≤ r) (hs : r < s)
    (floor : ∀ α, 0 ≤ p.floor α ∧ p.floor α+H ≤ (G:ℝ)^250 ∧
      p.floor α+H/2+H/(2*(G:ℝ)^2) ≤ p.floor α+H)
    (limit : ∀ m, (W m).hi*(G:ℝ)^250 ≤ Erdos366.Rho.top v.resPrime n₀ r s) :
    let u := restrictTo D₁ p j₁
    let x₁ := restrictTo D₁ p (j₁ ∘ fun c : Padded d => e₁ (Sum.inl c))
    let t := restrictTo D₁ p (j₁ ∘ fun c : U₀ => e₁ (Sum.inr c))
    let σ := isolate232 D₁ p j₁ e₁
    let A := common1616 R U M
    let hf := Sum.elim h (fun _ : Y₀ => H)
    let hb := Sum.elim (fun j => H-h j) (fun _ : Y₀ => 0)
    ∀ L₁ : Read Z.series (fun _ => u.env),
    let F := L₁ ⊔ (base u pr l + extension u A hf).read Z
    let Y := (base u pr l + extension u A hb).read Z
    (∀ g m (i : L₀) x, active185 d g (middle1567 d m) (i.val+1) x →
      ∀ α b, jet1559 u Z g (i.val+1) r s (W m) (p.floor α+H)
        (signal u α b (ident1615 E F₀ (Sum.inl x))) ≤ F) →
    ∃ (f : Gal(E/ℚ) → Fin d.mesh.N → L₀ → U₀ → ℝ)
      (w : ∀ j, PPlace E (q j) → U₀ → ℝ) (S : Finset (Curve1731 Z t.env)),
      (∀ g m a c, 0 ≤ f g m a c/(G:ℝ)^2 ∧ f g m a c/(G:ℝ)^2 ≤ H/(2*(G:ℝ)^2)) ∧
      (∀ j a c, 0 ≤ w j a c/(G:ℝ)^2 ∧ w j a c/(G:ℝ)^2 ≤ H/(2*(G:ℝ)^2)) ∧
      (∀ g m a, (∑ z, f g m a z) =
        (∑ i ∈ pivots (jetSubspace d M 1 g (middle1567 d m) (a.val+1)), (H-h i))/2) ∧
      ((∑ z, ∑ i, ∑ u : PPlace E (q i), w i u z / (G:ℝ)^2 * Real.log (Nat.card (rf186 u.val))) =
        (∑ i, (H-h i) * (Module.finrank ℚ E : ℝ) * Real.log (q i))/2/(G:ℝ)^2) ∧
      (∀ Q ∈ S, good1731 Z u.env x₁.env t.env σ F Y ((middle1638 t pr l (H/2)).read Z) Q) ∧
      recovers1735 Z t H ord r s q W f w S := by
  intro u x₁ t σ A hf hb L₁ F Y active
  obtain ⟨z,w₁,f,z',w₂,w,prop,huse,sec,att,sw,lim,_,bf,bw,sf,sw'⟩ :=
    simultaneous1723 d hq ht ha hh layer ord
  have hi : ∀ i, 0 ≤ h i := fun i => (hh i).1.le
  have jets := fun (α : Fin p.A) (b : Fin (batch G)) (g : Gal(E/ℚ)) (m : Fin d.mesh.N)
      (i : L₀) => jetList1733 d Z pr l g (W m) p R U M α b h (w₁ g m i) (z g m i)
      (active185 d g (middle1567 d m) (i.val+1)) ord (f g m i) ha.antitone hi
      (fun j => (prop g m i j).2.1) (fun j => (prop g m i j).2.2.1)
      (fun j => (prop g m i j).1) (huse g m i) (fun j => (lim g m i j).2)
      hH hκ (by omega : 1 ≤ i.val+1) hn (by have := i.isLt; omega : i.val+1+n₀-1 ≤ r)
      hs (floor α).1
      ((mul_le_mul_of_nonneg_left (floor α).2.1 ((W m).pos.trans (W m).lt).le).trans (limit m))
      ((mul_le_mul_of_nonneg_left ((floor α).2.2.trans (floor α).2.1)
        ((W m).pos.trans (W m).lt).le).trans (limit m))
      L₁ (fun x e => active g m i x e α b) (sec g m i)
  obtain ⟨S₁,h₁,h₂⟩ := combine1735 Z t H ord r s q W f w u.env x₁.env σ F Y
    ((middle1638 t pr l (H/2)).read Z) jets
    (fun α b j a => residueList1734 d Z pr l p α b (att j a) (sw j a) hi L₁)
  exact ⟨f,w,S₁,bf,bw,sf,sw' _,h₁,h₂⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.actual1740
