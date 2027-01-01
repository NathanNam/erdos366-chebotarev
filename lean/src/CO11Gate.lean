import CN11Final
import AR76Natural
namespace Erdos366.LinearGate
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange Erdos366.TapPrice Erdos366.Projection
open Erdos366.MixedGate Erdos366.RemovalGate
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open scoped Classical
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {α : Type} {u : Ultrafilter α} {T : Series u} {β : Type}
    {I J B C : Sector} {r H : ℝ} {t : Tree β Unit}
variable {W : World T} {F : Type} [CommRing F] [Finite F]
    {x y : β → W.Val (fun _ => F)} {z w : W.Val (fun _ => F)}

/-- Products count leaf occurrences. This avoids an implicit no-repetitions
assumption when using a labelled tree. -/
def weight {R : Type} [Mul R] (p : β → R) : Tree β Unit → R
  | .leaf _ l => p l
  | .node _ _ s t => weight p s * weight p t

def timesBy (W : World T) {R : Type} [Mul R] (a : R) (x : W.Val (fun _ => R)) :
    W.Val (fun _ => R) := fun i s => a * x i s

theorem scaled_floor (a : F) (h : W.Has (Probe.tap 0 : Probe T B (fun _ => F)) z) :
    W.Has (Probe.tap 0 : Probe T B (fun _ => F)) (timesBy W a z) := by
  obtain ⟨ty,at0⟩ := World.has_tap.mp h
  exact World.has_tap.mpr ⟨ty.map (fun _ v => a*v), at0.map (fun _ v => a*v)⟩

/-- Scalar action on the actual cut. The argument is covariant and needs
no inverse in the finite quotient, even when a scalar reduces to zero. -/
theorem scaled_fragment {l k : W.Val (fun _ => F)} (a b : F) (j : J ≤ I)
    (f : Fragment W I J (mix W (times (fun _ => F) ()) l k) w) :
    Fragment W I J
      (mix W (times (fun _ => F) ()) (timesBy W a l) (timesBy W b k))
      (timesBy W (a*b) w) := by
  let ψ : ∀ _ : α, F →+ F := fun _ => AddMonoidHom.mul (a*b)
  have e : mix W (times (fun _ => F) ()) (timesBy W a l) (timesBy W b k) =
      send W ψ (mix W (times (fun _ => F) ()) l k) := by
    funext i s
    change a * l i s * (b * k i s) = a * b * (l i s * k i s)
    exact mul_mul_mul_comm _ _ _ _
  rw [e]
  exact map_fragment j ψ f

theorem gate {l k l' k' : W.Val (fun _ => F)} (a b : F)
    (ib : B ≤ I) (ic : C ≤ I) (ij : J ≤ I) (sh : Shares B C J) (hr : 0 ≤ r)
    (tl : W.Has (Probe.tap 0 : Probe T B (fun _ => F)) l)
    (tk : W.Has (Probe.tap 0 : Probe T C (fun _ => F)) k)
    (tl' : W.Has (Probe.tap 0 : Probe T B (fun _ => F)) l')
    (tk' : W.Has (Probe.tap 0 : Probe T C (fun _ => F)) k')
    (dl : W.At (up (3*r)) (l' - timesBy W a l))
    (dk : W.At (up (3*r)) (k' - timesBy W b k))
    (fo : Fragment W I J (mix W (times (fun _ => F) ()) l k) w)
    (fn : Fragment W I J (mix W (times (fun _ => F) ()) l' k') z) :
    W.At (up r) (z - timesBy W (a*b) w) := by
  have ha := scaled_floor a tl
  have hb := scaled_floor b tk
  let m := times (fun _ : α => F) ()
  exact QuotientTerm.step ib ic ij sh m hr le_rfl tl' ha tk' hb dl dk
    (at_height ij (mix_floor ib ic m tl' tk') fn r)
    (at_height ij (mix_floor ib ic m ha hb) (scaled_fragment a b ij fo) r)


end
end Erdos366.LinearGate
