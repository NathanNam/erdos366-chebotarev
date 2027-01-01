import SK1026End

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


section joined1027
open Finset Real Sensor Profile Asymptotic ScaledModel
attribute [local instance] Cone.costs
open ProbeCalculus.Internal.Ctx
variable {ι : Type} {u : Ultrafilter ι} {C : Series u}
    {X T : ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    {A : ∀ j, Env (X j)} {Γ : ProbeCalculus.Internal.Ctx C T} {p : ∀ j, T j → X j}
set_option maxHeartbeats 600000
set_option maxRecDepth 47000

theorem join1027 {J D : Type} [Fintype J] [Fintype D] {Y : ι → Type}
    (hx : Γ.Assigns A p) (a : J → Plane) (f : J → D → ∀ j, X j → Y j)
    (hat : ∀ k i, Γ.At (fun _ => a k) (fun j z => f k i j (p j z))) :
    ∃ R : Read C A, (∀ k i, Read.tap (a k) (f k i) ≤ R) ∧
      ∀ W : Read C A, Γ.eval (R ⊔ W : Read C A) p = Γ.eval W p := by
  let span := fun v : J × D => (Read.tap (a v.1) (f v.1 v.2) : Read C A)
  refine ⟨univ.sup span,fun k i => ?_,?_⟩
  · change span (k,i) ≤ univ.sup span
    exact Finset.le_sup (f:=span) (mem_univ (k,i))
  let h₀ := fun v : J × D => f v.1 v.2
  let g₀ := fun v : J × D => a v.1
  have given (v : J × D) (_ : v ∈ univ) : Γ.At (fun _ => g₀ v) (fun j z => h₀ v j (p j z)) := by
    obtain ⟨k,i⟩ := v
    exact hat k i
  intro W
  exact supplied1024 hx univ h₀ g₀ given W

end joined1027

open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {D : Type} [Fintype D] {N : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 17000

theorem actual1027
    (l : Fin (N+1) → D → ℝ) (R r₀ α c C : ℝ)
    (hi : ∀ k : Fin N, Function.Injective (l k.succ))
    (hr : 0 < R) (h₀ : 0 < r₀) (ha : 0 ≤ α) (hc : 0 < c)
    (horder : ∀ i, StrictMono fun k => l k i) (hl : ∀ k i, 2*r₀ ≤ l k i) :
    let F := reserve977 α R r₀ (Fintype.card D)
    let B := width977 α R r₀ (Fintype.card D)
    ∀ᶠ S : ℝ in atTop,
    ∀ (K : Type) [Field K] [NumberField K] (v : FinPlace K) (κ : ℝ)
      (L : ScaledModel v κ) [WindowLaws L] [Bose] (I : Sector) (X : L.ι → Type)
      [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] (A : ∀ j, Env (X j))
      (Z : Type) [Finite Z] (proj : ∀ j, X j → Z),
    ∀ (P : Finset Nat.Primes) (G₀ : Type) [Field G₀] [CharZero G₀] [IsAlgClosed G₀]
    (σ : G₀ →+* L.B),

    ∀ θ H : ℝ, (N:ℝ)*S + F ≤ θ → θ ≤ C*S → S^2 - C*S ≤ H →
    ∀ δ : Fin (N+1) → D → ℝ, (∀ k i, |δ k i| ≤ α) →
    ∀ h : Fin N → D → ℝ, (∀ k i, |h k i - clock967 θ S k.castSucc| ≤ α) →
    let a := bed967 (N:=N) θ S F
    let T := drop967 (N:=N) θ S H
    let w := coeff962 l δ T
    let levels := fun p : Fin (N+1) × D => height961 h a p.1 p.2
    ∀ (T₀ : L.ι → Type) [∀ j, Finite (T₀ j)] [∀ j, Nonempty (T₀ j)]
      (Γ : ProbeCalculus.Internal.Ctx L.series T₀) (p : ∀ j, T₀ j → X j),
    Γ.Assigns A p →
    ∀ (g : Fin N → D → Z → G₀),
    (∀ k i, ∀ᶠ j in L.U, (A j).Typed I (g k i ∘ proj j)) → (∀ k i z, IsIntegral ℤ (g k i z)) →
    (∀ (k : Fin N) i, Γ.At (fun _ => up (clock967 θ S k.castSucc - α))
      (fun j z => g k i (proj j (p j z)))) →
    let windows := windows1019 I A σ proj ⊥ l h g
    ∀ (J : Type) [Fintype J] (ρ : Fin N → D → J → D)
      (τ : Fin N → D → J → G₀ →+* G₀) (inv : Fin N → D → J → Bool)
      (e : Fin N → D → J → L.I → L.B)
      (M : Fin N → L.I → Matrix D D L.B)
      (v₀ : D → L.I → L.B),
    (∀ k i, ∀ᶠ m in L.u, ∀ s, (L.lab m).av (e k i s m) ≤ exp (-(c*S/L.b m))) →
    (∀ k, ∀ᶠ m in L.u, ∀ t i, (L.lab m).av (M k m t i) ≤
      exp (-(safe936 (w k.succ) R t i/L.b m))) →
    (∀ i, ∀ᶠ m in L.u, (L.lab m).av (v₀ i m) = exp (-(w 0 i/L.b m))) →
    ∀ d : D → L.ι → ℕ,
    let f₀ := fun k i => signal1017 P σ proj (Fin (N+1) × D) (g k i)
    let y₀ := fun (k : Fin N) i s => component1018 P σ proj (k.castSucc,ρ k i s)
      (g k (ρ k i s)) (τ k i s) (inv k i s)
    let n₀ := fun k i => letter998 (X:=X) P G₀ σ (Fin (N+1) × D) (k,i) false
    let x₀ := fun k : Fin N => rawInput984 (f₀ k) (n₀ k.castSucc) (e k) (y₀ k)
    let z₀ := raw983 x₀ (n₀ (Fin.last N)) M
    let q := fun j => ∑ i, (finite991 (L.series.lab j) (fun s => v₀ i j.1 * z₀ 0 i j s) (d i j)).atSite (up H)
    (rawBill1009 L.series I (alphabet998 L P) levels Γ.b
      (fun j => (q j).comap (fun z => (p j z.1,z.2))) Γ.A - Γ.price) -
      (Asymptotic.mk L.U (fun j => I.mass * (∑ p : P, log (size995 p.val (L.b j.1))) *
        ∑ k, levels k) +
        ∑ i, toll L I (baseline952 H (fun k => height961 h a k i) (fun k => T k*l k i))) -
      Γ.eval windows p ≤
      Asymptotic.const L.U (I.mass * (Fintype.card D *
        ((2:ℝ) * ((N+1:ℕ):ℝ) * (4*(4*B)^2/S)) - ∑ k, ∑ i, δ k i/l k i)) := by
  intro F B
  filter_upwards [finite1026 l R r₀ α c C hi hr h₀ ha hc horder hl] with
    S hp K iK iN v κ L iW iB I X iF iX A Z iZ proj P G₀ iG iCh iA σ θ H ht hθ hH δ hd h hh
      a T w levels T₀ tF tX Γ p hassign g hg hint hat windows J inst ρ τ inv e M v₀ he hm hv d
      f₀ y₀ n₀ x₀ z₀ q
  obtain ⟨bare,hgt,free⟩ := join1027 (Y:=fun _ => G₀) hassign
    (fun k : Fin N => up (clock967 θ S k.castSucc - α))
    (fun k i j => g k i ∘ proj j) hat
  let W := windows1019 I A σ proj bare l h g
  have hb : bare ≤ W := le_sup_left
  have eW : Γ.eval W p = Γ.eval windows p := by
    have ee : W = bare ⊔ windows := by simp only [W,windows,windows1019,bot_sup_eq]
    exact Eq.trans (congrArg (fun R : Read L.series A => Γ.eval R p) ee)
      (free windows)
  let η := fun (_ : Fin (N+1)) (_ : D) (j : L.ι) => label997 P (L.b j.1) G₀ L σ false
  rw [← fresh999 L I P levels]
  refine le_trans (sub_le_sub le_rfl eW.le) ?_
  refine hp K v κ L I X A (alphabet998 L P) θ H ht hθ hH δ hd h hh
    T₀ Γ p W hassign J f₀ η y₀ e M v₀
    (fun k i => lift1017 I A P σ proj _ (g k i) (hg k i) (hint k i))
    (fun k i => lifts998 I A P G₀ σ (k,i) false)
    (fun k i s => lift1018 I A P σ proj (k.castSucc,ρ k i s) (g k (ρ k i s))
      (τ k i s) (inv k i s) (hg _ _) (hint _ _))
    he hm hv ?_ ?_ (ordinary1019 I A P σ proj bare l h g hg levels) d
  · intro k i
    exact tap1017 I A P σ proj levels W (g k i) ((hgt k i).trans hb)
  intro k i s
  have he' : clock967 θ S k.castSucc - α ≤ levels (k.castSucc,ρ k i s) := by
    dsimp only [levels,height961]
    rw [Fin.lastCases_castSucc]
    linarith only [(abs_le.mp (hh k (ρ k i s))).1]
  exact tap1018 I A P σ proj (k.castSucc,ρ k i s) (g k (ρ k i s)) (τ k i s) (inv k i s)
    levels he' W ((hgt _ _).trans hb)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.join1027
#print axioms Erdos366.Skeleton.Neutral.actual1027
