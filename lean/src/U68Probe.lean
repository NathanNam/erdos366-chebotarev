import U68Length
import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws

namespace Erdos366.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open Global366 Global366.SymStep Global366.Jet
open Global366.Jet.L63 Global366.Jet.L62 OAI.NumberTheory.Beal.Jets NumberField
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {s t : ℤ} {g h : Fontaine.Branch p K}

variable {u v w : Tilt p} {j k : ℕ}

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
variable {ι : Type} {ω : Ultrafilter ι} {L : Series ω} {I : Sector}
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {a : Plane} {P Q M : Probe L I Y} {ρ : Asymptotic ω}

/-- Source and target supply in the actual upstream reading calculus. -/
def Supplies {Z : ι → Type} [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
    (P Q : Probe L I Z) : Prop :=
  ∀ (W : World L) (x : W.Val Z), W.Has P x → W.Has Q x

theorem supply_iff : Supplies P Q ↔ Q ≤ P := Probe.le_iff.symm

theorem pull_supply (f : ∀ i, X i →+ Y i)
    (hM : (M.pull a f).cap a = M.cap a)
    (p0 : Probe.tap a ≤ P) (p1 : P ≤ M) (q0 : Probe.tap a ≤ Q) (q1 : Q ≤ M) :
    Supplies (P.pull a f) (Q.pull a f) ↔ Supplies P Q := by
  have hd : (M.pull a f).len - ((Probe.tap a : Probe L I Y).pull a f).len =
      M.len - (Probe.tap a : Probe L I Y).len := by
    rw [Probe.pull_tap]
    exact hM
  rw [supply_iff,supply_iff,← Probe.defect_eq_zero,← Probe.defect_eq_zero (P := Q),
      Probe.defect_pull_interval f _ _ hd q0 q1 p0 p1]

theorem frame_test (hu : u ≠ 0) (hv : v ≠ 0) (hk : 1 ≤ k) (hρ : ρ ≠ 0)
    (hQ : Q.cap a = ((k:ℝ)*nu p v) • ρ)
    (hPQ : (Q ⊓ P).cap a =
       aLength p ((prism p).R K) (((prism p).R K) ⧸ (slotJet s g u j ⊔ slotJet t h v k)) • ρ) :
    Supplies P Q ↔ nu p v ≤ nu p u ∧ (slotXi (prism p) s g)^j ∈ slotJet t h v k := by
  have hz : Q.defect P = (Q.cap a) - (Q ⊓ P).cap a := by
    rw [Probe.defect_eq_sub_inf,Probe.cap,Probe.cap,sub_sub_sub_cancel_right]
  rw [supply_iff,← Probe.defect_eq_zero,hz,hQ,hPQ,sub_eq_zero,eq_comm,
      smul_left_inj hρ,length_test s g t h v hv u j k,inclusion s g t h hu hv j hk]

end
end Erdos366.Jets
