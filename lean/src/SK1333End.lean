import SK1332End
import SK1192End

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


open Finset WindowPrice Profile Sensor ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx
set_option maxHeartbeats 12000000
set_option maxRecDepth 97000
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) [L.WindowLaws]

variable {n : ℕ} {A : Fin n → Test1162 K} (C : Cascade1162 A)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {B : ∀ i, Env (X i)} (p : ∀ i, X i → ∀ u, (A u).X)
    (hp : ∀ᶠ j in L.U, (B j).Local (Env.pi (fun u => env1162 (A u))) (p j))
    {F : Type} [Field F] (η : K →+* F) (σ : F →+* L.B) (hs : σ.comp η = L.emb)


open Asymptotic ProbeCalculus.Internal.Ctx
variable {T : L.ι → Type} [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
   {Γ : ProbeCalculus.Internal.Ctx L.series T}
   {Δ : ∀ m, ProbeCalculus.Internal.Ctx (L.lab m).series (fun j => T (m,j))}
   (y : ∀ j, T j → X j)
omit [L.WindowLaws] [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] in
include hp in
theorem local1333 :
    let d := signal1162 C η
    let V := values1035 d
    let R := fun _ : L.ι => Env.atom C.sector V
    let q := actual1035 d p
    ∀ᶠ j in L.U, (B j).Local (R j) (q j) := by
  intro d V R q
  filter_upwards [hp] with j hj
  rw [show R j = Env.atom C.sector V from rfl,Env.local_atom]
  intro x y e
  apply Subtype.ext
  funext ki
  obtain ⟨k,i⟩ := ki
  have h := hj e (C.page k)
  rw [← (C.legs k i).2.1] at h
  have hw := ((A (C.page k)).w (C.col k i)).typed h
  change signal1162 C η k i (p j x) = signal1162 C η k i (p j y)
  simp only [signal1162,arg1162,hw]

include hp hs in
theorem window1333 (S c s : ℝ)
    (hy : Γ.Assigns B y)
    (hΔ : ProbeCalculus.Internal.Ctx.Slices (L:=fun m => (L.lab m).series) (u:=L.u)
      (Γ.shift (fun _ => up c)) Δ)
    (ha : (Γ.shift (fun _ => up c)).At (fun _ => up (-s))
      (fun j x => actual1035 (signal1162 C η) p j (y j x))) :
    let d := signal1162 C η
    let V := values1035 d
    let R := fun _ : L.ι => Env.atom C.sector V
    let g := fun (k : Fin C.n) (i : Fin C.m) (v' : V) => v'.val (k,i)
    let proj := fun _ : L.ι => (id : V → V)
    let q := actual1035 d p
    let win := fun m => window1037 ((Δ m).shift (fun _ => up s))
      (layers1042 C.sector R σ proj C.edge (fun k i => levels1162 C S k i + s) g m)
      (fun j x => q (m,j) (y (m,j) x))
    Asymptotic.mk L.U (fun j => win j.1 j.2) =
      Γ.eval (request1192 L C (B:=B) p S c) y := by
  intro d V R g proj q win
  have hv (k) (i) : ∀ᶠ j in L.U, (R j).Typed C.sector (g k i ∘ proj j) :=
    .of_forall fun _ => Env.typed_atom
  have hl (k) (i) : 0 < C.edge k i := by
    rw [← on1186 C k]
    exact positive1186 C k i
  have hq : Γ.Assigns R (fun j x => q j (y j x)) :=
    hy.map (local1333 L C p hp η)
  refine (slices1332 C.sector R σ proj C.edge (levels1162 C S) g hv hl hq c s ha hΔ).trans ?_
  rw [pack1042 C.sector R σ proj C.edge _ g hv,← pack1192 L C p hp η σ hs S c]
  exact (ProbeCalculus.Internal.Ctx.eval_comap hy _ q).symm


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.local1333
#print axioms Erdos366.Skeleton.Neutral.window1333
