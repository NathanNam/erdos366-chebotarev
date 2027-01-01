import SK1252End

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


open Real Finset LocalModel Profile Sensor Asymptotic ScaledModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 18000000
set_option maxRecDepth 62000

variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (I : Sector)
    (P₀ : Finset Nat.Primes)

open Asymptotic ScaledModel
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (M : ScaledModel v κ) (ι₀ : A →+* M.B)


open Sensor World

open WindowPrice 

variable {J : Type} [Fintype J] {Y : J → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    {A₀ : ∀ i, Env (Y i)} (w w' : ∀ i, Win K (A₀ i)) (B : J → Band)
    (h : J → ℝ) (b : ℝ) (off α β s : J → ℝ)

def beam1253 (S : ℝ) (i : J) :=
  terminal1201 (S^2) S (S^2*(B i).lo + α i) (S*(B i).hi+β i) (max 0 (-s i))

def prices1253 (S : ℝ) (t : J → ℝ) (i : J) : Asymptotic M.U :=
  let h₀ := tops1211 (w' i).cut (h i) (off i)
  let z := up (t i-(b+S))
  Asymptotic.mk M.U (fun k =>
      nominal1229 P₀ (M.lab k.1) (M.b k.1) S (B i) h₀ +
      extra1241 (p:=(w' i).cut.parts) P₀ (w' i).cut.I (M.b k.1) z) -
    Asymptotic.const M.U ((w i).cut.I.mass * (α i/(B i).lo + β i/(B i).hi +
      ((w' i).slope v κ + s i)*(1/(B i).lo-1/(B i).hi)))

abbrev shape1253 (i : J) := together1251 (p:=(w' i).cut.parts) P₀ M

section
variable {X : M.ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    {A₁ : ∀ k, Env (X k)} (l : ∀ i k, X k → Y i)

def ordinary1253 (S : ℝ) (t : J → ℝ) (f g e : J → M.I → M.B) (i : J) :
    Fresh1247 M.series X (shape1253 P₀ M w' i) :=
  sensor1251 P₀ M ι₀ (fun j => tops1211 (w' i).cut (h i) (off i) j + S)
    (beam1253 B α β s S i) (f i) (g i) (e i) (w' i).d (w' i).cut.I
    (fun k y => M.emb ((w' i).x (l i k y))) (up (t i-(b+S)))

def reads1253 (t : J → ℝ) (i : J) : Read M.series A₁ :=
  ((w i).read M (B i) (h i-b+t i) ((w i).slope v κ+s i)).comap (l i)

end

theorem family1253 (hv : v.resPrime ∈ P₀)
    (hc : ∀ i, (w' i).cut = (w i).cut)
    (hx : ∀ i z, ((w' i).x z:K) / ((w' i).d:K) = ((w i).x z:K) / ((w i).d:K))
    (ho : ∀ i, off i + 2*|(w' i).slope v κ+s i|/(B i).lo ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ S : ℝ in atTop, ∀ (M : ScaledModel v κ) (ι₀ : A →+* M.B)
      {D : M.ι → Type} [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
      {Γ : ProbeCalculus.Internal.Ctx M.series D} {X : M.ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
      {A₁ : ∀ k, Env (X k)} (p₀ : ∀ k, D k → X k) (l : ∀ i k, X k → Y i) (W : Read M.series A₁),
    Γ.Assigns A₁ p₀ → (∀ i, ∀ᶠ k in M.U, (A₁ k).Local (A₀ i) (l i k)) → ∀ t : J → ℝ,
    (∀ i, 0 ≤ t i) → (∀ i, Γ.At (fun _ => up (t i)) (fun k z => l i k (p₀ k z))) →
    ∀ f g e : J → M.I → M.B,
    (∀ i, ∀ᶠ m in M.u, (M.lab m).av (f i m) = exp (-((S^2*(B i).lo+α i) / M.b m))) →
    (∀ i, ∀ᶠ m in M.u, (M.lab m).av (g i m) = exp (-((S^2*(B i).lo+α i+s i) / M.b m))) →
    (∀ i, ∀ᶠ m in M.u, (M.lab m).av (e i m) =
      exp (-((S^2*(B i).lo+α i+(S*(B i).hi+β i)) / M.b m))) →
    (∀ i, s i = 0 → ∀ᶠ m in M.u, g i m = f i m) →
    let R := ordinary1253 P₀ M ι₀ w' B h b off α β s l S t f g e
    let U := reads1253 (A₁:=A₁) M w B h b s l t
    let C := prices1253 P₀ M w w' B h b off α β s S t
    ∃ δ : ℝ, |δ| ≤ ε ∧
      amount1247 (attach1247 (joined1248 R) Γ p₀) (fun k y => p₀ k y.1) W -
      amount1247 Γ p₀ (W ⊔ univ.sup U) = (∑ i, C i) + Asymptotic.const M.U δ := by
  let d := ε / (Fintype.card J + 1 : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have he := eventually_all.mpr fun i => factor1252 (A:=A) (κ:=κ) P₀
    (w i) (w' i) hv (B i) (h i) b (off i) (α i) (β i) (s i) (hc i) (hx i) (ho i) d hd
  filter_upwards [he] with S k M ι₀ D _ _ Γ X _ _ A₁ p₀ l W hΓ hl t ht hf f g e h₁ h₂ h₃ h₄ R U C
  have step : changes1250 R Γ p₀ U C (fun _ => d) := by
    intro i H _ _ Δ proj hproj W'
    exact k i M ι₀ (fun j z => p₀ j (proj j z)) (l i) W' (hΓ.ext hproj) (hl i) (t i)
      (ht i) ((hf i).ext hproj) (f i) (g i) (e i) (h₁ i) (h₂ i) (h₃ i) (h₄ i)
  obtain ⟨δ,hδ,hp⟩ := batch1250 Γ p₀ R U C (fun _ => d) W step
  refine ⟨δ,hδ.trans ?_,hp⟩
  rw [Finset.sum_const,card_univ,nsmul_eq_mul]
  have hp' : (Fintype.card J + 1 : ℝ)*d = ε := by
    unfold d
    field_simp
  linarith


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.beam1253
#print axioms Erdos366.Skeleton.Neutral.prices1253
#print axioms Erdos366.Skeleton.Neutral.shape1253
#print axioms Erdos366.Skeleton.Neutral.ordinary1253
#print axioms Erdos366.Skeleton.Neutral.reads1253
#print axioms Erdos366.Skeleton.Neutral.family1253
