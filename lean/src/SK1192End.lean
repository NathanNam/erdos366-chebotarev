import SK1191End
import SK1042End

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


def request1192 (S a : ℝ) : Read L.series B :=
  univ.sup fun k : Fin C.n => univ.sup fun i : Fin C.m =>
    let u := C.page k
    let m := C.col k i
    let w := (A u).w m
    (w.read L ((A u).band m) ((A u).h m - (a + ((A u).level : ℝ)*S))
      (w.slope v κ)).comap (fun j x => p j x u)

include hp hs in
theorem pack1192 (S a : ℝ) :
    let d := signal1162 C η
    let V := values1035 d
    let R := fun _ : L.ι => Env.atom C.sector V
    let g := fun (k : Fin C.n) (i : Fin C.m) (v' : V) => v'.val (k,i)
    let proj := fun _ : L.ι => (id : V → V)
    let t := fun k i => levels1162 C S k i - a
    let q := actual1035 d p
    ((Read.pack L.u (layers1042 (L:=L) C.sector R σ proj C.edge t g)).comap q :
      Read L.series B) = request1192 L C (B:=B) p S a := by
  intro d V R g proj t q
  have hv (k) (i) : ∀ᶠ j in L.U, (R j).Typed C.sector (g k i ∘ proj j) :=
    .of_forall fun _ => Env.typed_atom
  have hq : ∀ᶠ j in L.U, (B j).Local (R j) (q j) := by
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
  rw [← pack1042 C.sector R σ proj C.edge t g hv]
  unfold windows1019
  rw [bot_sup_eq,Read.comap_finset_sup hq, request1192]
  refine Finset.sup_congr rfl fun k _ => ?_
  rw [demand944,Read.comap_finset_sup hq]
  refine Finset.sup_congr rfl fun i _ => ?_
  have hx : ∀ᶠ j in L.U, (R j).Typed C.sector (fun x => L.red j (σ (g k i (proj j x)))) :=
    (hv k i).mono fun j h => h.post (fun z => L.red j (σ z))
  exact (Read.comap_read hq hx
    (L.view (Cut.full C.sector) .id 0 (bands1005 C.edge t k i))).trans
    (row1191 L C p hp η σ hs S a k i).symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.request1192
#print axioms Erdos366.Skeleton.Neutral.pack1192
