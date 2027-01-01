import SK1163End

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


open Finset Real LocalModel LocalModel.BoseImpl Seed ProbeCalculus Profile
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 9000000
set_option maxRecDepth 60000
variable {B A : Type} [Field B] [CharZero B] [Field A] [CharZero A] [IsAlgClosed A]
    {p : Nat.Primes} (L : LocalModel B p) (I : Sector) (σ : A →+* B)
    (P₀ : Finset Nat.Primes)

open Asymptotic ScaledModel
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (M : ScaledModel v κ) (ι₀ : A →+* M.B)

/-- The hinge price for the source alphabet, with the two limit orders
retained. This supplies the single-symbol lower estimate at 3755–59. -/
theorem hinge1163 (hp : v.resPrime ∈ P₀) {h D : ℝ} (hh : 0 < h) (hd : 0 < D) :
    let Q := M.win I .id 0 (fun r => max 0 (h - D/r))
    Q.len = (Q.read (fun j z => M.red j (ι₀ (symbol996 P₀ (M.b j.1) A z))) :
      Read M.series (fun j => Env.atom I (alphabet998 M P₀ j))).cost := by
  let u := fun j => (M.lab j).lab.scl (D/M.b j)
  have hu (j) : (M.lab j).av (u j) = exp (-(D / M.b j)) := av_scl _ _
  have hs (j) := div_pos hd (M.b_pos j)
  have key := (proved1163 P₀ _ hp I ι₀ (h/2) D (by positivity) hd).2
    M.u M.b M.b_pos M.tendsto_b M.lab u hu
  have he (j) : (radial (M.lab j) I h (D/M.b j)).len = Asymptotic.const (LocalModel.U M.B)
      (capacity1163 (M.lab j) I (h/2) D (M.b j)) := by
    rw [integral1163 _ I (M.b_pos j) hd,show 2*(h/2) = h by ring]
    exact len_radial _ _ _ (hs j)
  have hr (j) : (request (M.lab j) I (label1163 (M.lab j) ι₀ P₀ (M.b j)) h
      (D/M.b j)).cost = Asymptotic.const (LocalModel.U M.B)
        (increment1163 (M.lab j) I ι₀ P₀ (h/2) (M.b j) (u j)) := by
    rw [raw1163 _ I ι₀ P₀ (M.b_pos j) hd _ _ (hu j),show 2*(h/2) = h by ring]
    exact cost_request _ _ _ _ (hs j)
  dsimp only
  rw [win_hinge hd, up_zero,
    ← Read.pack_read (A := fun i _ => Env.atom I (letters996 P₀ (M.b i)))
      (f := fun i k x => (M.lab i).red k (ι₀ (symbol996 P₀ (M.b i) A x)))
      _ (.of_forall fun _ => .of_forall fun _ => Env.typed_atom),
    Probe.len_pack,Read.cost_pack]
  change Asymptotic.pack M.u (LocalModel.U M.B)
      (fun j => (radial (M.lab j) I h (D/M.b j)).len) =
    Asymptotic.pack M.u (LocalModel.U M.B) (fun j =>
      (request (M.lab j) I (label1163 (M.lab j) ι₀ P₀ (M.b j)) h (D/M.b j)).cost)
  simp_rw [he,hr]
  rw [pack_const,pack_const,key]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.hinge1163
