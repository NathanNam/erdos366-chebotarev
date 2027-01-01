import SK1251Iso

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
variable {Y : Type} [Finite Y] [Nonempty Y] {A₀ : Env Y} (w v' : Win K A₀)
theorem factor1252 (hv : v.resPrime ∈ P₀) (B : Band) (h b off α β s : ℝ)
    (hc : v'.cut = w.cut)
    (hx : ∀ z, (v'.x z:K) / (v'.d:K) = (w.x z:K) / (w.d:K))
    (ho : off + 2*|v'.slope v κ+s|/B.lo ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ S : ℝ in atTop, ∀ (M : ScaledModel v κ) (ι₀ : A →+* M.B) {D : M.ι → Type} [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
      {Γ : ProbeCalculus.Internal.Ctx M.series D} {X : M.ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
      {A₁ : ∀ k, Env (X k)} (p₀ : ∀ k, D k → X k) (l : ∀ k, X k → Y) (W : Read M.series A₁),
    Γ.Assigns A₁ p₀ → (∀ᶠ k in M.U, (A₁ k).Local A₀ (l k)) → ∀ t : ℝ,
    0 ≤ t → Γ.At (fun _ => up t) (fun k z => l k (p₀ k z)) → ∀ (f g e : M.I → M.B),
    (∀ᶠ m in M.u, (M.lab m).av (f m) = exp (-((S^2*B.lo+α) / M.b m))) →
    (∀ᶠ m in M.u, (M.lab m).av (g m) = exp (-((S^2*B.lo+α+s) / M.b m))) →
    (∀ᶠ m in M.u, (M.lab m).av (e m) = exp (-((S^2*B.lo+α+(S*B.hi+β)) / M.b m))) →
    (s = 0 → ∀ᶠ m in M.u, g m = f m) →
    let q := max 0 (-s)
    let c := v'.slope v κ+s
    let t₀ := terminal1201 (S^2) S (S^2*B.lo+α) (S*B.hi+β) q
    let h₀ := tops1211 v'.cut h off
    let a₀ := fun j => h₀ j+S
    let z := up (t-(b+S))
    let R := sensor1251 P₀ M ι₀ a₀ t₀ f g e v'.d v'.cut.I
      (fun k y => M.emb (v'.x (l k y))) z
    let U := (w.read M B (h-b+t) (w.slope v κ+s)).comap (B:=A₁) l
    let C := Asymptotic.mk M.U (fun k =>
        nominal1229 P₀ (M.lab k.1) (M.b k.1) S B h₀ +
        extra1241 (p:=v'.cut.parts) P₀ v'.cut.I (M.b k.1) z) -
      Asymptotic.const M.U (w.cut.I.mass * (α/B.lo + β/B.hi + c*(1/B.lo-1/B.hi)))
    ∃ δ : ℝ, |δ| ≤ ε ∧
      amount1247 (attach1247 R Γ p₀) (fun k y => p₀ k y.1) W -
      amount1247 Γ p₀ (W ⊔ U) = C + Asymptotic.const M.U δ := by
  filter_upwards [retained1246 (A:=A) (κ:=κ) P₀ w v' hv B h b off α β s hc hx ho ε hε]
    with S k M ι₀ D _ _ Γ X _ _ A₁ p₀ l W hΓ hl t ht hf f g e h₁ h₂ h₃ h₄ q c t₀ h₀ a₀ z R U C
  obtain ⟨δ,hδ,hp⟩ := k M ι₀ p₀ l W hΓ hl t ht hf f g e h₁ h₂ h₃ h₄
  refine ⟨δ,hδ,?_⟩
  unfold R
  rw [ordinary1251]
  rw [map_sub] at hp
  exact (sub_eq_iff_eq_add.mp hp).trans (by dsimp only [C,c,h₀,z]; abel)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.factor1252
