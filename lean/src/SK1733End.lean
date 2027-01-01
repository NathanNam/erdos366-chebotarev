import SK1728End
import SK1729End
import SK1730End
import SK1731End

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
set_option maxHeartbeats 2350000
set_option maxRecDepth 22000
local notation "Y₀" => Extra (Padded d)
local notation "N" => Count d
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀
local notation "D₁" => blank1593 d Y₀
local notation "j₁" => spare1595 d Y₀
local notation "e₁" => Equiv.symm (Equiv.sumAssoc (Padded d) (Tail (Padded d) (Coord n S)) Y₀)
local notation "F₀" => Alphabet d ⊕ Y₀
variable {v : FinPlace E} {κ H : ℝ} (Z : ScaledModel v κ) (pr : Finset Nat.Primes) (l : ℕ)
  {q n₀ r s : ℕ} (g : Gal(E/ℚ)) (W : Band)

theorem jetList1733 (p : Plan D₁ G)
    (R : Matrix (Fin N) (Fin N) (𝓞 E)) (U : Matrix (Fin N) Y₀ (𝓞 E))
    (M : Rows d) (α : Fin p.A) (b : Fin (batch G))
    (h w : Fin N → ℝ) (z : Fin N → Fin N → E) (mark : Alphabet d → Prop)
    (ord : U₀ ≃ Fin (Fintype.card U₀)) (f : U₀ → ℝ)
    (ha : Antitone h) (hi : ∀ i, 0 ≤ h i) (hw : ∀ i, h i ≤ w i) (hh : ∀ i, w i ≤ H)
    (hz : ∀ i, Erdos366.Skeleton.Depths.first (z i) i)
    (useZ : ∀ i, h i < w i → (∀ j, safe v.resPrime.val (z i j)) ∧
      forwardUse v.resPrime.val (R*M) U mark h (w i) (z i))
    (lim : ∀ i, ((w i-h i)/2)/(G:ℝ)^2 ≤ H/(2*(G:ℝ)^2))
    (hH : 0 ≤ H)
    (hκ : 0 < κ) (hq : 1 ≤ q) (hn : 1 ≤ n₀) (hr : q+n₀-1 ≤ r) (hs : r < s)
    (floor : 0 ≤ p.floor α) (maxH : W.hi*(p.floor α+H) ≤ Erdos366.Rho.top v.resPrime n₀ r s)
    (maxB : W.hi*(p.floor α+H/2+H/(2*(G:ℝ)^2)) ≤ Erdos366.Rho.top v.resPrime n₀ r s) :
    let u := restrictTo D₁ p j₁
    let x₁ := restrictTo D₁ p (j₁ ∘ fun c : Padded d => e₁ (Sum.inl c))
    let t := restrictTo D₁ p (j₁ ∘ fun c : U₀ => e₁ (Sum.inr c))
    let σ := isolate232 D₁ p j₁ e₁
    let A := common1616 R U M
    let B := appendCols ((R*M).submatrix id (Sum.inr : Tail (Padded d) (Coord n S) → _)) U
    let hf := Sum.elim h (fun _ : Y₀ => H)
    let hb := Sum.elim (fun j => H-h j) (fun _ : Y₀ => 0)
    ∀ L₁ : Read Z.series (fun _ => u.env),
    let F := L₁ ⊔ (base u pr l + extension u A hf).read Z
    let Y := (base u pr l + extension u A hb).read Z
    (∀ x, mark x → jet1559 u Z g q r s W (p.floor α+H)
      (signal u α b (ident1615 E F₀ (Sum.inl x))) ≤ F) →
    secure1666 v.resPrime.val (Matrix.of fun i j => ∑ k, z i k * (B k j : E))
      (fun i => (w i-h i)/2) ord f →
    ∃ S : Finset (Curve1731 Z t.env), (∀ Q ∈ S, good1731 Z u.env x₁.env t.env σ F Y
      ((middle1638 t pr l (H/2)).read Z) Q) ∧
    ∀ Y₁, available1731 Z t.env G S Y₁ → ∀ c : U₀,
      Read.tap (up (t.floor α+H/2)) (fun _ => signal t α b (ident1615 E U₀ c)) ≤ Y₁ →
      (∀ j, ord j < ord c → Read.tap (up (t.floor α+H/2+H/(2*(G:ℝ)^2)))
        (fun _ => signal t α b (ident1615 E U₀ j)) ≤ Y₁) →
      jet1559 t Z g q r s W (t.floor α+H/2+f c/(G:ℝ)^2)
        (signal t α b (ident1615 E U₀ c)) ≤ Y₁ := by
  intro u x₁ t σ A B hf hb L₁ F Y seen secure
  let χ := fun i j => red1664 v.resPrime.property r (∑ k, z i k * (B k j : E))
  let X := fun j => signal t α b (ident1615 E U₀ j)
  let gain := fun i => (w i-h i)/2
  let Q := fun i y => ((arithmetic Z t.out (incl v) g 0 q r s
    (W.up 0 (t.floor α+H/2+y))).read (fun _ x => ∑ j, χ i j * modO (v.resPrime.val^r) (X j x)) :
    Read Z.series (fun _ => t.env))
  have pos (i : Fin N) (e : 0 < gain i) : h i < w i :=
    by dsimp [gain] at e; linarith only [e]
  have ok (i : Fin N) (e : 0 < gain i) :
      good1731 Z u.env x₁.env t.env σ F Y ((middle1638 t pr l (H/2)).read Z) (gain i,Q i) := by
    refine ⟨jetCurve1729 Z t α b g W (χ i) pr l (hi i) (hw i) (hh i)
      floor hκ hq hn hr hs maxH, ?_⟩
    obtain ⟨h₁,h₂⟩ := useZ i (pos i e)
    exact actualJet1728 d Z pr l g W p R U M α b h i (w i) (z i) mark ha (hi i) (hw i)
      (hh i) (hz i) h₁ h₂ hκ hq hn hr hs floor maxH L₁ seen
  obtain ⟨T,hT,hread⟩ := list1731 (G:=G) Z u.env x₁.env t.env σ F Y
    ((middle1638 t pr l (H/2)).read Z) gain Q ok
  refine ⟨T,hT,?_⟩
  intro Y₁ av c mid prev
  exact recovered1730 Z t α b B z gain ord f g W hκ hq hn hr hs hH floor maxB secure
    (fun i e => (useZ i (pos i e)).1) lim c Y₁ mid prev (hread _ av)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.jetList1733
