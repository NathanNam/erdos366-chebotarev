import BJ78Match
import BJ78Embed

namespace Erdos366.BinaryGate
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

open Erdos366.TapPrice Erdos366.DigitMotion Erdos366.GateExpansion
variable {F : Type} [Field F] [Fintype F] {n N : ℕ} {B C I J : Sector}

def takeSlot (F : Type) [Field F] {k N : ℕ} (hk : k ≤ N) (j : Fin k) (_ : α) :=
  slot F N (Fin.castLE hk j)

omit [Fintype F] in
theorem prefix_eq {k : ℕ} (hk : k ≤ N) (x : Vec k F) (j : Fin k) (i : α) :
    takeSlot F hk j i (packIn F k N x) = x j := by
  unfold takeSlot
  rw [lookup_slot]
  simp [packIn,atIndex]

/-- The actual supplied path is lifted back to the original labelled words.
The fragment is transported along this lift, never selected a second time. -/
theorem join_aligned (hn : 2*n ≤ N)
    (j : J ≤ I) {z : Input T F J (2*n)}
    (join : Joined I (atom T F B n) (atom T F C n) z)
    (x : Bool → α → (Bool → Letter F n) → Letter F N)
    (ok : ∀ᶠ i in u, ∀ b w, x b i w = packIn F n N (w b ())) :
    Aligned (warm T (sectorOf B C) (fun _ : Unit => F) (fun _ _ => n) |(0:ℝ)| 0)
      I (fun (_ : Unit) _ => op F N) x (tree B C J) (takeSlot F hn) z.ctx z.val := by
  obtain ⟨l,b,path,fr⟩ := join
  obtain ⟨A,_,_,Λ,k,d,f,h,c⟩ := lift_path path (label_iso F n B C T)
  have g := Erdos366.DoubleGate.via_map j (follows_pull fr h.ext)
    (fun _ => packIn F (2*n) N)
  refine ⟨A,_,_,Λ,k,b,_,d,f,stabilize B C _ _ g ?_,h,?_⟩
  · filter_upwards [ok] with i hi
    intro w
    change packIn F (2*n) N (convolution n F ((l i (d i w)).1) ((l i (d i w)).2)) =
      op F N (x false i (k i w)) (x true i (k i w))
    rw [hi,hi,op_eq _ _ hn,← c i w]
    rfl
  · intro i w a
    exact prefix_eq hn (z.val i (d i w)) a i

end
end Erdos366.BinaryGate
