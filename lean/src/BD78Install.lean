import BD78Table
import BD78Read

namespace Erdos366.DoubleGate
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
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I B J : Sector} {V : Type} {v : V} {d : Fin 3 → V → ℕ}
    {k : ℕ} {K D ε ρ h Z s : ℝ} {c : Fin 3 → ℝ} {tag : Fin 3 → Sector}
    {R : α → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    {t : ∀ i, R i} {q : ∀ i, R i →+* F i}
variable {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
    {A : V → Type} {e : ∀ i, P i → ∀ b, Words A (d b)}
    {f : ∀ b, ℕ → ∀ i, Words A (d b) → R i}
    {y : ∀ i, P i → Board k (R i)} {z : ∀ i, P i → R i} {w : ∀ i, P i → F i}
variable [Fintype V] [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]

/-- One intermediate array and two final readings. -/
def Installed (Γ : Ctx T P) (I B J : Sector) (e : ∀ i, P i → ∀ b : Fin 3, Words A (d b))
    (k : ℕ) (f : ∀ b : Fin 3, ℕ → ∀ i, Words A (d b) → R i)
    (v : V) (t : ∀ i, R i) (q : ∀ i, R i →+* F i)
    (y : ∀ i, P i → Board k (R i)) (z : ∀ i, P i → R i) (w : ∀ i, P i → F i) :=
  Follows Γ I B (fun i => panel k f i ∘ e i) y ∧
  Follows Γ I J (outR k t f e y) z ∧ Follows Γ I J (outF k q v f e y) w

omit [Fintype V] [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)] in
theorem installed_pull {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Δ : Ctx T Q} {j : ∀ i, Q i → P i} (p : Installed Γ I B J e k f v t q y z w)
    (a : Γ.Ext Δ j) :
    Installed Δ I B J (fun i => e i ∘ j i) k f v t q
      (fun i => y i ∘ j i) (fun i => z i ∘ j i) (fun i => w i ∘ j i) :=
  ⟨follows_pull p.1 a,follows_pull p.2.1 a,follows_pull p.2.2 a⟩

theorem install {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (ho : Situated I (branch tag B J)) (ext : (warm T tag A d |s| s).Ext Γ e)
    (k : ℕ) (f : ∀ b, ℕ → ∀ i, Words A (d b) → R i)
    (v : V) (t : ∀ i, R i) (q : ∀ i, R i →+* F i) :
    ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (b : Asymptotic u)
      (y : ∀ i, Q i → Board k (R i)) (z : ∀ i, Q i → R i) (w : ∀ i, Q i → F i),
      FreePath Γ Δ j b ∧ Installed Δ I B J (fun i => e i ∘ j i) k f v t q y z w := by
  have hb : B ≤ I := ho.2.2.1.1
  have ha := floor_pull (table_ready T A ho d s (panel k f)) ext
  obtain ⟨Q,_,_,Δ,j,_,y,p,hy⟩ := attach_one hc hb ha
  let e' := fun i => e i ∘ j i
  have tb' := floor_pull (table_ready T A ho d s (fun _ => id)) (ext.trans (extends_free p))
  have tb : Floor Δ I e' := tb'
  have hr : Floor Δ I (outR k t f e' y) := combine hb hy.1 tb
    (fun i r x => rootR k (t i) r (fun n => f 2 n i (x 2)))
  have hf : Floor Δ I (outF k q v f e' y) := combine hb hy.1 tb
    (fun i r x => rootF k (q i) (fun b => d b v) r (fun n => f 2 n i (x 2)))
  obtain ⟨Q',_,_,Ξ,j',_,z,w,p',hz,hw⟩ := attach_both hc ho.1 hr hf
  exact ⟨Q',_,_,Ξ,_,_,(fun i => y i ∘ j' i),z,w,compose p p',follows_pull hy (extends_free p'),hz,hw⟩

end
end Erdos366.DoubleGate
