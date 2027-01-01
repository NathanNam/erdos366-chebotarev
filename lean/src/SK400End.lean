import SK400Output
import SK398End
import SK396End
import SK392End
import SK255Scalars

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


open Erdos366.Prices.Cut Gauss PowerPrice Erdos366.Hermite
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] (P : WindowPrice.Mux K A J (Fin 2) N)
  {F : Type} [Field F] [Algebra ℚ F] {ι : K →+* F} (S : Gauss.System ι)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 16000000
set_option maxRecDepth 15000

theorem cold400 (κ M : ℝ) (C : Fin 2 → ℝ) (R₀ : Fin 2 → Fin (N+1) → ℝ) (T : Fin N → ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ b : ℝ, 0 < b → ∀ α ε : ℝ, 0 ≤ ε →
    ∀ (R : Rig F (P.Assign b) P.Term) (a : Plane), (∀ i, R.trial.site i = a) →
    ∀ (n m : ℕ) (U : P.Assign b → Data382 (aux342 P b F) N) (x₀ : P.Assign b),
      (∀ x, controls400 P b (U x)) →
      (∀ x, (U x).c = (U x₀).c) → (∀ x, (U x).C = (U x₀).C) →
      (∀ x, (U x).r = (U x₀).r) → (∀ x, (U x).s = (U x₀).s) →
      (∀ x, (U x).t = (U x₀).t) →
    let u := noise298 P b
    let Y := recode290 R.trial (route290 P b)
    let z := fun x => pair382 P b R (ins331 u) n (MvPolynomial.X (Sum.inl none)) x (U x)
    let W := diff331 (F:=F) u • matrix382 (z x₀).x
    let w := modeW291 P b true (sensorW210 P H b α ε)
    let ρ := pad w + (fun o : Option ν[b] => (κ/b) * o.elim (-M) (shift384 P b C R₀ T))
    let v₀ := S.arena.x ρ
    let φ := ev331 u S.arena.emb v₀
    let y := fun i x => φ (line382 (z x) i)
    ∃ Q : P.Assign b → (Fin 2 → Fin (Nat.card (P.Assign b))) → aux342 P b F,
      (∀ x k, (∀ i, k i = 0) → Q x k = 0) ∧
      (∀ (B : Type) [Field B] [Algebra ℚ B] (σ : F →+* B) (v : Option ν[b] → B) x k,
        original300 Y u Q σ v x k =
          (∏ s : Fin 2, PowerPrice.mark (send290 (route290 P b) (v ∘ some)) s (k s)) *
          hermiteR m (ev331 u σ v ∘ line382 (z x)) (W.map (ev331 u σ v))
            (index250 (X:=P.Assign b) k)) ∧
      (⟨Y.gears.idx,Y.gears.lay,original300 Y u Q S.arena.emb v₀⟩ :
        Fam S.cold.lab.K (P.Assign b)) ∈ (∑ i, (Leg.power S.cold.lab (y i)).atSite a).lower := by
  filter_upwards [eventual396 (B:=S.B) (F:=F) P κ M C R₀ T] with H hH
  intro b hb α ε hε R a ha n m U x₀ hu hc hC hr hs ht u Y z W w ρ v₀ φ y
  have hv : ∀ o, S.cold.av (v₀ o) = Real.exp (-ρ o) := S.generic_cold.av_x ρ
  have hg := hH b hb α ε S.cold.av S.arena.emb v₀ hv
  have hn := noise398 P H b α ε κ M C R₀ T S.cold.av v₀ hv
  have ho (x) := output400 P b R n x (U x) (hu x) S.cold.av S.cold.ultra
    S.arena.emb v₀ (scalar255 S) hn (hg 0 1)
  obtain ⟨Q,h₀,he,hbody⟩ := body392 P b R n m U x₀ hc hC hr hs ht
  exact ⟨Q,h₀,he,hbody S.cold.lab S.arena.emb v₀ a ha (rat255 S)
    (fun i x => (ho x).1 i) (ho x₀).2
    (marker399 P H b α ε κ M hb hε C R₀ T S.cold.av v₀ hv)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cold400
