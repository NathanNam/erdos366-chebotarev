import BC78Change
import BE78Read
import BE78Warm

namespace Erdos366.ForestGate
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.Projection
open Erdos366.SharedEval Erdos366.GuardShift Erdos366.MatchCarry Erdos366.GateHeat
open Erdos366.GateExpansion
variable {α β δ V : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I B C J : Sector} {v : V} {d : β → V → ℕ}
    {k : ℕ} {K D ε ρ h Z s : ℝ} {c : β → ℝ} {tag : β → Sector} {l r : Tree β δ}
    {R : α → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    {t : ∀ i, R i} {q : ∀ i, R i →+* F i}
variable {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] {Δ : Ctx T Q} {j : ∀ i, Q i → P i}
    {A : V → Type} {e : ∀ i, P i → ∀ b, Words A (d b)}
    {f : ∀ b, ℕ → ∀ i, Words A (d b) → R i}
    {z : ∀ i, P i → R i} {w : ℕ → ∀ i, P i → F i}

variable {X : α → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
    {a a' b b' : Signal P X}

def Close (Γ : Ctx T P) (B : Sector) (a b : Signal P X) :=
  Floor Γ B a ∧ Floor Γ B b ∧ ∀ h : ℝ, (canonical Γ).At (up h) (port Γ a - port Γ b)

omit [∀ i, Finite (X i)] in
theorem same (ha : Floor Γ B a) : Close Γ B a a :=
  ⟨ha,ha,fun _ => by rw [sub_self];exact World.at_zero⟩

theorem product_mask (g : Between B J C) (l : B ≤ I) (r : C ≤ I) (j : J ≤ I)
    (u : Close Γ B a a') (v : Close Γ C b b') (H : ℝ) :
    Masked (canonical Γ) I J H (port Γ (multiply a b) - port Γ (multiply a' b')) := by
  have x := World.has_tap.mp (floor_has u.2.1)
  have y := World.has_tap.mp (floor_has v.1)
  exact raw_change_all g l r j (fun _ => AddMonoidHom.mul)
    (World.has_tap.mp (floor_has u.1)).1 y.1 x.1 (World.has_tap.mp (floor_has v.2.1)).1
    (v := 0) (w := 0) (by rw [up_zero];exact x.2) (by rw [up_zero];exact y.2) u.2.2 v.2.2 H

def outerSum (L : List ℕ) (b : ℕ → Signal P X) : Signal P X :=
  fun i x => (L.map fun n => b n i x).sum

theorem sum_mask (g : Between B J C) (l : B ≤ I) (r : C ≤ I) (j : J ≤ I)
    {x y x' y' : ℕ → Signal P X} (L : List ℕ)
    (u : ∀ i ∈ L, Close Γ B (x i) (x' i)) (v : ∀ i ∈ L, Close Γ C (y i) (y' i)) (H : ℝ) :
    Masked (canonical Γ) I J H
      (port Γ (outerSum L (fun i => multiply (x i) (y i))) -
       port Γ (outerSum L (fun i => multiply (x' i) (y' i)))) := by
  induction L with
  | nil =>
    change Masked (canonical Γ) I J H ((0 : (canonical Γ).Val X) - 0)
    exact ⟨0,by simp⟩
  | cons n L ih =>
    have he (b : ℕ → Signal P X) :
        port Γ (outerSum (n::L) b) =
          port Γ (b n) + port Γ (outerSum L b) := by
      funext i ω
      simp [TapPrice.port,outerSum]
    rw [he,he,add_sub_add_comm]
    exact mask_plus j (product_mask g l r j (u n List.mem_cons_self) (v n List.mem_cons_self) H)
      (ih (fun i h => u i (List.mem_cons_of_mem _ h)) (fun i h => v i (List.mem_cons_of_mem _ h)))

end
end Erdos366.ForestGate
