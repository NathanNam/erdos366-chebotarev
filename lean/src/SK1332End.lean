import SK1331End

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} 
    {κ : ℝ} {L : ScaledModel v κ} (I : Sector)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) {N : ℕ}
set_option maxHeartbeats 1050000
set_option maxRecDepth 62000


variable {F : Type} [Field F]
    (σ : F →+* L.B) {Z : Type} (proj : ∀ j, X j → Z)

variable {D : Type} [Fintype D]
    (l : Fin (N+1) → D → ℝ)
    (h : Fin N → D → ℝ) (f : Fin N → D → Z → F)

variable {T : L.ι → Type} [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    {Γ : ProbeCalculus.Internal.Ctx L.series T}
    {Δ : ∀ m, ProbeCalculus.Internal.Ctx (L.lab m).series (fun j => T (m,j))}
    {p : ∀ j, T j → X j}

open ProbeCalculus.Internal.Ctx

theorem slices1332 [WindowLaws L] (hv : ∀ k i, ∀ᶠ j in L.U, (A j).Typed I (f k i ∘ proj j))
    (hl : ∀ k i, 0 < l k i) (hp : Γ.Assigns A p) (c t : ℝ)
    (ha : (Γ.shift (fun _ => up c)).At (fun _ => up (-t)) p)
    (hs : ProbeCalculus.Internal.Ctx.Slices (L:=fun m => (L.lab m).series) (u:=L.u)
      (Γ.shift (fun _ => up c)) Δ) :
    let win := fun m => window1037 ((Δ m).shift (fun _ => up t))
      (layers1042 I A σ proj l (fun k i => h k i + t) f m) (fun j => p (m,j))
    Asymptotic.mk L.U (fun j => win j.1 j.2) =
      Γ.eval (windows1019 I A σ proj ⊥ l (fun k i => h k i - c) f) p := by
  intro win
  rw [← common1331 I A σ proj l h f hv hl hp c t ha]
  unfold windowValue1033
  have ht : ((Γ.shift (fun _ => up c)).shift (fun _ => up t)).Assigns A p :=
    assign1029 (Γ:=Γ.shift (fun _ => up c)) hp.1 ha (by simp)
  rw [layersPrice1043 I A σ proj l (fun k i => h k i + t) f hv t ht hs,
    ← Asymptotic.pack_mk L.u (LocalModel.U L.B) win]
  exact congrArg (Asymptotic.pack L.u (LocalModel.U L.B)) (funext fun m => windowPrice1037 _)

variable {U : Type} [Fintype U] (P : Finset Nat.Primes) (height : U → ℝ)
    (w : ∀ j, Body (L.series.lab j) (X j × (U → alphabet998 L P j)))

omit [∀ j, Nonempty (X j)] in
theorem sensor1332
    (hs : ProbeCalculus.Internal.Ctx.Slices (L:=fun m => (L.lab m).series) (u:=L.u) Γ Δ)
    (p : ∀ j, T j → X j) :
    let q := fun k => (w k).comap (fun y : T k × (U → alphabet998 L P k) => (p k y.1,y.2))
    let sen := fun m => sensor1037 I (fun j => alphabet998 L P (m,j)) height (Δ m) (fun j => q (m,j))
    Asymptotic.mk L.U (fun j => sen j.1 j.2) =
      (attach1247 (fresh1330 I (alphabet998 L P) height w) Γ p).price - Γ.price := by
  intro q sen
  rw [← increment1330]
  apply Asymptotic.mk_congr
  refine L.eventually_iff.mpr (hs.mono fun m hm => .of_forall fun j => ?_)
  simp only [sen,sensor1037,price1037,(hm j).1,(hm j).2]
  rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.slices1332
#print axioms Erdos366.Skeleton.Neutral.sensor1332
