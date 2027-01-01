import SK1725End
import SK1726End
import SK1702End
import SK1705End
import SK1710End
import SK1709End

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

theorem actualJet1728 (p : Plan D₁ G)
    (R : Matrix (Fin N) (Fin N) (𝓞 E)) (U : Matrix (Fin N) Y₀ (𝓞 E))
    (M : Rows d) (α : Fin p.A) (b : Fin (batch G))
    (h : Fin N → ℝ) (i : Fin N) (w : ℝ) (z : Fin N → E) (mark : Alphabet d → Prop)
    (ha : Antitone h) (hi : 0 ≤ h i) (hw : h i ≤ w) (hh : w ≤ H)
    (hz : Erdos366.Skeleton.Depths.first z i) (safeZ : ∀ j, safe v.resPrime.val (z j))
    (useZ : forwardUse v.resPrime.val (R*M) U mark h w z)
    (hκ : 0 < κ) (hq : 1 ≤ q) (hn : 1 ≤ n₀) (hr : q+n₀-1 ≤ r) (hs : r < s)
    (floor : 0 ≤ p.floor α) (maxH : W.hi*(p.floor α+H) ≤ Erdos366.Rho.top v.resPrime n₀ r s) :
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
    Nonempty (Attachment1724 u.env x₁.env t.env σ F Y
      ((arithmetic Z t.out (incl v) g 0 q r s (W.up 0 (t.floor α+H/2+(w-h i)/2))).read
        (fun _ y => ∑ j, red1664 v.resPrime.property r (∑ k, z k * (B k j : E)) *
          modO (v.resPrime.val^r) (signal t α b (ident1615 E U₀ j) y)))) := by
  intro u x₁ t σ A B hf hb L₁ F Y hot
  let X := fun x : Alphabet d => signal u α b (ident1615 E F₀ (Sum.inl x))
  let X' := fun y : Y₀ => signal u α b (ident1615 E F₀ (Sum.inr y))
  let T := row1702 (R*M) U X X'
  let C := (R*M).submatrix id (Sum.inl : Padded d → Alphabet d)
  let φ := modO (v.resPrime.val^r) (K:=E)
  let red := red1664 v.resPrime.property r (E:=E)
  let c := fun x => red (∑ k, z k * (C k x:E))
  let e := fun j => red (∑ k, z k * (B k j:E))
  have tx : ∀ j, u.env.Typed u.out (X j) := fun j => typed1721 u α b _
  have ty : ∀ j, u.env.Typed u.out (X' j) := fun j => typed1721 u α b _
  obtain ⟨eq,aux,split,_⟩ := isolated1709 d p R U M α b
  have left := weightedTyped1726 x₁ α b φ c
  have right := weightedTyped1726 t α b φ e
  refine jet1725 Z F Y g W (isolateEnv232 D₁ p j₁ e₁).local hi hw hh floor hκ hq hn hr hs maxH
    _ _ (fun y => ∑ k, red (z k) * φ (T k y)) left right ?_ ?_ ?_
  · intro y
    refine (sum_congr rfl fun k _ => congrArg (fun v₀ => red (z k) * φ v₀) (split k y)).trans ?_
    exact jetSplit1710 C B (fun j => signal x₁ α b (ident1615 E (Padded d) j) (σ y).1)
      (fun j => signal t α b (ident1615 E U₀ j) (σ y).2) v.resPrime.property r safeZ
  · refine forward1702 Z u.out g W (R*M) U X X' z F hκ hq hn hr hs floor
      (hi.trans hw) hh maxH useZ tx ty ?_ ?_ hot
    · intro k
      have hk := literal1721 u pr l Z A hf α b (Sum.inl k)
      rw [eq k] at hk
      exact hk.trans le_sup_right
    · intro y
      have hy := literal1721 u pr l Z A hf α b (Sum.inr y)
      rw [aux y] at hy
      exact hy.trans le_sup_right
  · refine reverse1705 Z u.out g q r s W T z Y hκ
      (add_nonneg floor (sub_nonneg.mpr (hw.trans hh))) (typed1702 u.out (R*M) U X X' tx ty)
      hz ha ?_
    intro k
    have hk := literal1721 u pr l Z A hb α b (Sum.inl k)
    rw [eq k] at hk
    exact hk

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.actualJet1728
