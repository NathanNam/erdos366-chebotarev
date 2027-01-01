import SK1190End
import SK1169End
import SK1162Actual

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
    (L : ScaledModel v κ) [L.WindowLaws] (T : Test1162 K) (j : Fin T.m)

theorem bare1191 (h : full1162 T j) (t : ℝ) :
    (T.w j).read L (T.band j) t ((T.w j).slope v κ) =
      (L.view (T.w j).cut .id 0 ((T.band j).up 0 t)).read
        (fun k x => L.red k (L.emb (arg1162 T j x))) := by
  let z : T.X → 𝓞 K := fun x => ⟨_,h.2 x⟩
  have ht : (env1162 T).Typed (T.w j).cut.I z := by
    intro x y e
    apply Subtype.ext
    exact (T.w j).typed.post (fun x : 𝓞 K => (x : K) / ((T.w j).d : K)) e
  let u : Win K (env1162 T) := ⟨(T.w j).cut,z,ht,1,one_ne_zero,0,le_rfl⟩
  have hd : u.d = 1 := rfl
  have hx (x) : (u.x x : K) / (u.d : K) = arg1162 T j x := by
    rw [hd]
    exact div_one (arg1162 T j x)
  have he := reclear1169 L (T.w j) u rfl hx (T.band j) t 0
  have hg : (fun k x => L.red k (L.emb (arg1162 T j x))) =
      fun k x => L.glob k (u.x x) := by
    funext k x
    exact L.red_emb k (u.x x)
  have h₀ : u.slope v κ = 0 := Win.slope_one hd
  simp only [add_zero] at he
  refine he.symm.trans ((congrArg (fun s => u.read L (T.band j) t s) h₀).trans ?_)
  change (L.view (T.w j).cut .id 0 ((T.band j).lid 0 t 0)).read
    (fun k x => L.glob k (u.x x)) = _
  rw [Band.lid_zero,hg]
  rfl

variable {n : ℕ} {A : Fin n → Test1162 K} (C : Cascade1162 A)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {B : ∀ i, Env (X i)} (p : ∀ i, X i → ∀ u, (A u).X)
    (hp : ∀ᶠ j in L.U, (B j).Local (Env.pi (fun u => env1162 (A u))) (p j))
    {F : Type} [Field F] (η : K →+* F) (σ : F →+* L.B) (hs : σ.comp η = L.emb)

include hp hs in
theorem row1191 (S a : ℝ) (k : Fin C.n) (i : Fin C.m) :
    let u := C.page k
    let m := C.col k i
    let t := fun k i => levels1162 C S k i - a
    let w := (A u).w m
    ((w.read L ((A u).band m) ((A u).h m - (a + ((A u).level : ℝ)*S)) (w.slope v κ)).comap
        (fun j x => p j x u) : Read L.series B) =
    (L.view (Cut.full C.sector) .id 0 (bands1005 C.edge t k i)).read
      (fun j x => L.red j (σ (signal1162 C η k i (p j x)))) := by
  intro u m t w
  obtain ⟨hf,hI,hlo,hhi⟩ := C.legs k i
  have hc : w.cut = Cut.full C.sector := Cut.ext hI (hf.1.trans hI)
  have hl : ∀ᶠ j in L.U, (B j).Local (env1162 (A u)) (fun x => p j x u) :=
    hp.mono fun _ h _ _ _ e => h e u
  have ht : ∀ᶠ j in L.U, (env1162 (A u)).Typed w.cut.I
      (fun x => L.red j (L.emb (arg1162 (A u) m x))) :=
    .of_forall fun j => w.typed.post (fun x : 𝓞 K => L.red j (L.emb ((x : K)/(w.d : K))))
  have htop : (A u).h m - (a + ((A u).level : ℝ)*S) = t k i := by
    unfold t levels1162
    rw [clock56]
    dsimp only [u,m]
    ring
  have hb : ((A u).band m).up 0 (t k i) = bands1005 C.edge t k i := by
    unfold Band.up bands1005
    rw [Band.coe_eq]
    dsimp only [u,m]
    rw [hlo,hhi]
  have hfun : (fun j (x : X j) => L.red j (σ (signal1162 C η k i (p j x)))) =
      fun j x => L.red j (L.emb (arg1162 (A u) m (p j x u))) :=
    funext fun j => funext fun x => congrArg (L.red j) (RingHom.congr_fun hs _)
  unfold w
  rw [htop,bare1191 L (A u) m hf,hb,hfun,← hc]
  exact Read.comap_read hl ht (L.view w.cut .id 0 (bands1005 C.edge t k i))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bare1191
#print axioms Erdos366.Skeleton.Neutral.row1191
