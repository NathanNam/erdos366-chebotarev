import BM78Input

namespace Erdos366.SupplyGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.BinaryGate Erdos366.RecursiveGate
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.VectorGate

variable {V β : Type} [Fintype V] [Fintype β] {F : V → Type}
    [∀ v, Field (F v)] [∀ v, Fintype (F v)] {I J : Sector}
    {tag : β → Sector} {d : β → V → ℕ} {s : Tree β Unit} {n N : V → ℕ}
open Erdos366.JointGate Erdos366.GuardShift 
open Erdos366.FreshGate (ambient)
variable {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {Γ Δ : Ctx T P} {z H h δ : ℝ} {j : ∀ i, P i → ∀ b, Words F (d b)}

variable {ι : Type} [Fintype ι] {A : β → Type} [∀ b, Fintype (A b)]
    {g : ∀ b, A b → (ι → ℤ)} {out : ∀ b, (ι → ℤ) → Words F (d b)}
    {φ : ∀ _ : α, (ι → ℤ) →+ RawRows F N}

variable {S : Shape} {q : List (Slot n)} 

def slope (k : Slot n) := 1 - (k.2.val:ℝ) / n k.1

omit [Fintype V] in
theorem slopes (k : Slot n) : slope k ∈ Set.Icc (0:ℝ) 1 := by
  have f : (k.2.val:ℝ) < n k.1 := by exact_mod_cast k.2.isLt
  have t : (0:ℝ) ≤ k.2.val := by positivity
  exact ⟨sub_nonneg.mpr ((div_le_one (t.trans_lt f)).mpr f.le),
    sub_le_self _ (by positivity)⟩

omit [Fintype V] in
theorem height_eq (h z : ℝ) (k : Slot n) :
    heights h slope z |z| k = tempAt (|z|+h) z (n k.1) k.2.val := by
  unfold heights slope tempAt
  ring

omit [Fintype ι] [∀ b, Fintype (A b)] in
/-- The same extension supplies every requested coefficient of the original
joint run, without replacing the chosen representatives. -/
theorem supply_all (a : Aligned S δ J n tag d s)
    (hd : 0 < δ) (ht : δ ≤ threshold (levels S))
    (r : J = Erdos366.FreshGate.strip 0 (halfWidth δ) (by unfold halfWidth; positivity))
    (code : Codes g d out) (pad : Pads u g out φ) (hn : ∀ v, n v ≤ N v)
    (ext : (warm T tag F d |z| z).Ext Γ j)
    (pay : Paid Γ j (h + levels S * (δ*|z|)) z)
    {y : ∀ i, P i → RawRows F N}
    (st : Stable Γ ambient (cross F N) (pull (inputs φ (ports g) (fun _ => decode code)) j) s y)
    (k : Slot n) :
    Γ.At (X := fun _ => F k.1) (fun _ => up (heights h slope z |z| k))
      (fun i => pick F N k i ∘ y i) := by
  obtain ⟨l,e,b,c⟩ := a.2.2.2 k.1
  have de : Erdos366.SiteGate.depth (plan l) = levels S := by rw [← shape_depth,e]
  have g₁ := hot_tree c (ready_inputs code pad ext pay k.1) (st.2 Γ.ext_refl)
  rw [← de] at ht
  rw [← de,← add_assoc] at g₁
  rw [height_eq]
  apply reflect_tap.mp
  exact hot_output hd ht r b g₁ (lt_of_lt_of_le k.2.isLt (hn k.1))

end
end Erdos366.SupplyGate
