import SK1530End
import SK266End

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


open Erdos366.MixedGate Erdos366.Projection Erdos366.RegisterGate Erdos366.TapPrice
open Erdos366.RemovalGate Erdos366.DigitMotion
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {U V : α → Type} [∀ i, Finite (U i)] [∀ i, Nonempty (U i)]
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)]
    {Γ : Ctx T U} {Δ : Ctx T V} {j : ∀ i, V i → U i}
    {D : α → Type} [∀ i, Finite (D i)] [∀ i, AddCommGroup (D i)]
    {I : Sector} {h : ℝ} {β δ : Type} {t : Tree β δ}
    {m : δ → ∀ i, D i →+ D i →+ D i} {z : β → ∀ i, U i → D i}

theorem realign1536 {W : World T} {X Y : β → W.Val D} {v : W.Val D}
    (hxy : ∀ n, ∀ᶠ i in u, X n i = Y n i) (hv : Erdos366.QuotientTerm.Realizes W I m X t v) :
    ∃ w, Erdos366.QuotientTerm.Realizes W I m Y t w ∧ (∀ᶠ i in u, v i = w i) ∧ (0 < depth t → v = w) := by
  induction t generalizing v with
  | leaf J k =>
    change v = X k at hv
    subst v
    exact ⟨Y k,rfl,hxy k,fun h => (Nat.lt_irrefl 0 h).elim⟩
  | node J f l r il ir =>
    obtain ⟨a,b,ha,hb,hc⟩ := hv
    obtain ⟨a',ha',ea,_⟩ := il ha
    obtain ⟨b',hb',eb,_⟩ := ir hb
    refine ⟨v,⟨a',b',ha',hb',hc.1,?_⟩,.of_forall fun _ => rfl,fun _ => rfl⟩
    intro h
    obtain ⟨c,hc'⟩ := hc.2 h
    refine ⟨c,hc'.congr ?_⟩
    filter_upwards [ea,eb] with i u₁ u₂
    funext w
    change m f i (a i w) (b i w) - v i w = m f i (a' i w) (b' i w) - v i w
    rw [u₁,u₂]

theorem replayPrice1536 {r e : Asymptotic u} {w : ∀ i, V i → D i}
    {q : List (Erdos366.Projection.Test T D (rootSector t) h)}
    (a : ProjectedQuote Γ I m z t (Erdos366.DigitMotion.targets U q) r)
    (p : Replay Γ Δ j e) (dep : 0 < depth t)
    (ty : Δ.Typed (rootSector t) w) (hv : Erdos366.TapPrice.Matches Δ I m (pull z j) t h w) :
    |joint (Erdos366.DigitMotion.targets U q) Δ j w - r| ≤ e := by
  obtain ⟨W,fw,nw,Ω,l,k,zero,path,sq⟩ := join_replays p (replay_empty Γ)
  have match₁ : Erdos366.TapPrice.Matches Ω I m (pull z k) t h (fun i => w i ∘ l i) := by
    intro F _ _ Ξ j' ex v st
    apply hv (zero.extension.trans ex) v
    refine ⟨st.1,?_⟩
    intro H _ _ Λ f ext
    have same : ∀ n, ∀ᶠ i in u,
        Erdos366.TapPrice.port Λ (pull (pull (pull z k) j') f n) i =
          Erdos366.TapPrice.port Λ (pull (pull (pull z j) (fun i => l i ∘ j' i)) f n) i := by
      intro n
      filter_upwards [sq] with i hi
      have hk : j i ∘ l i = k i := hi.commute
      unfold Erdos366.TapPrice.port Erdos366.TapPrice.pull
      rw [← hk]
      rfl
    obtain ⟨_,run,_,eq⟩ := realign1536 same (st.2 ext)
    rw [← eq dep] at run
    exact run
  have down := compare_chain a path (ty.ext zero.extension) match₁
  have hv₀ := old_list zero ((Erdos366.DigitMotion.targets U q).map (sendRequest T j w))
  rw [reindex_joint] at hv₀
  have eq := sub_eq_zero.mp (abs_nonpos_iff.mp hv₀)
  have move : joint (Erdos366.DigitMotion.targets U q) Ω k (fun i => w i ∘ l i) =
      joint (Erdos366.DigitMotion.targets U q) Δ j w := by
    simpa only [joint,Erdos366.DigitMotion.targets,List.map_map,Function.comp_def,sendRequest] using eq
  rw [← move]
  exact down

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.realign1536
#print axioms Erdos366.Skeleton.Neutral.replayPrice1536
