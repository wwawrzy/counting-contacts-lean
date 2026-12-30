/-
Copyright (c) 2026 Wojciech Wawrzyniak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wojciech Wawrzyniak
-/
import MdsLean.SimpleGraph.Minor.Contraction
import MdsLean.SimpleGraph.Connectivity.Whitney

/-!
# Kontrakcja krawędzi i 3-spójność (Diestel Lemat 3.2.1) — infrastruktura

Plik zawiera **infrastrukturę translacji separatorów** między grafem `G`
a grafem po kontrakcji `G/{u,v}`, niezbędną do dowodu Diestel Lemat 3.2.1
(każdy graf 3-spójny `G ≠ K^4` zawiera krawędź kontrybilną).

## Główne wyniki

* `contrSeparator_lift` — Jeśli usunięcie zbioru `S ⊆ V(G/uv)` rozłącza
  `G/uv`, to usunięcie pre-image `T = π⁻¹(S) ⊆ V(G)` rozłącza `G`.
  Dodatkowo `|T| ≤ |S| + 1` (wzbogacane o `u, v`).

* `contr_card_three_separator` — Jeśli `G` jest 3-spójny i `G/uv` ma
  separator `S` z `|S| ≤ 2`, to musi być `|S| = 2` oraz `[u] = [v] ∈ S`
  (klasa kontraktowanej krawędzi pojawia się w separatorze).

## Strategia (Diestel str. 45-46)

By_contra: zakładamy że dla każdej krawędzi `uv ∈ E(G)`, graf `G/uv` nie
jest 3-spójny (istnieje separator `|S| ≤ 2`). Z `contr_card_three_separator`
wnioskujemy że `S` zawsze zawiera klasę `[u]=[v]`, więc `T = π⁻¹(S)` ma
postać `{u, v, w}` dla pewnego `w ∈ V`. Wybór minimalny `|C|` (mniejszy
komponent `G - T`) daje sprzeczność lub `G ≃ K^4`.

## References

* Diestel, *Graph Theory*, 5th ed., Lemat 3.2.1 (str. 45-46).
-/

set_option linter.style.whitespace false
set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false

namespace SimpleGraph

namespace EdgeContraction

variable {V : Type*}

/-! ### Pre-image zbioru klas -/

section Preimage

variable [DecidableEq V]

/-- **Pre-image zbioru klas**: dla `S : Finset (ContrVertex u v)` definiujemy
zbiór wierzchołków `V` które rzutują się na element `S`. -/
def preimageSet (u v : V) (S : Finset (ContrVertex u v)) : Set V :=
  fun w => contrMk u v w ∈ S

/-- Charakteryzacja należenia do `preimageSet`. -/
@[simp] theorem mem_preimageSet_iff (u v : V)
    (S : Finset (ContrVertex u v)) (w : V) :
    w ∈ preimageSet u v S ↔ contrMk u v w ∈ S := Iff.rfl

/-- Pre-image zbioru zawierającego `[u]` zawiera również `v`. -/
theorem v_mem_preimageSet_of_mem (u v : V)
    (S : Finset (ContrVertex u v)) (h : contrMk u v u ∈ S) :
    v ∈ preimageSet u v S := by
  change contrMk u v v ∈ S
  rw [← contrMk_eq u v]; exact h

end Preimage

section PreimageFintype

variable [Fintype V] [DecidableEq V]

/-- Pre-image jako `Finset`. Dla każdego `w : V`, `[w] ∈ S` jest decydowalne. -/
noncomputable def preimageFinset (u v : V)
    (S : Finset (ContrVertex u v)) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => contrMk u v w ∈ S)

@[simp] theorem mem_preimageFinset_iff (u v : V)
    (S : Finset (ContrVertex u v)) (w : V) :
    w ∈ preimageFinset u v S ↔ contrMk u v w ∈ S := by
  classical
  unfold preimageFinset
  simp

end PreimageFintype

/-! ### Lemat o liczności pre-image -/

section CardPreimage

variable [Fintype V] [DecidableEq V]

/-- **Liczność pre-image**: `|π⁻¹(S)| ≤ |S| + 1`.

Dowód: surjekcja `π : V \ {v} ↠ V/uv` (z `contrMk_bijOn_compl_v`).
Pre-image `S ⊆ V/uv` w `V` ma co najwyżej `|S|` elementów ≠ v plus
opcjonalnie `v` sam (gdy `[v] ∈ S`). -/
theorem preimageFinset_card_le (u v : V) (huv : u ≠ v)
    (S : Finset (ContrVertex u v)) :
    (preimageFinset u v S).card ≤ S.card + 1 := by
  classical
  -- Bijekcja contrMk : V \ {v} → ContrVertex u v.
  -- preimageFinset u v S ⊆ (preimageFinset u v S \ {v}) ∪ {v}
  -- |preimageFinset u v S| ≤ |preimageFinset u v S \ {v}| + 1.
  -- A {w ≠ v | [w] ∈ S} ↔ S (przez injekcję), więc ≤ |S|.
  have hsub : preimageFinset u v S ⊆ (preimageFinset u v S).erase v ∪ {v} := by
    intro w hw
    by_cases hwv : w = v
    · subst hwv; simp
    · simp [Finset.mem_erase, hw, hwv]
  calc (preimageFinset u v S).card
      ≤ ((preimageFinset u v S).erase v ∪ {v}).card :=
        Finset.card_le_card hsub
    _ ≤ ((preimageFinset u v S).erase v).card + ({v} : Finset V).card :=
        Finset.card_union_le _ _
    _ = ((preimageFinset u v S).erase v).card + 1 := by
        rw [Finset.card_singleton]
    _ ≤ S.card + 1 := by
        -- {w ∈ V | w ≠ v ∧ [w] ∈ S} → S jest injekcją (przez contrMk_injOn_compl_v).
        have hinj : Set.InjOn (contrMk u v)
            ((preimageFinset u v S).erase v : Set V) := by
          intro a ha b hb hab
          simp only [Finset.coe_erase, Set.mem_diff, Finset.mem_coe] at ha hb
          exact contrMk_injOn_compl_v u v
            (Set.mem_setOf_eq ▸ ha.2) (Set.mem_setOf_eq ▸ hb.2) hab
        have hmaps : ∀ w ∈ ((preimageFinset u v S).erase v),
            contrMk u v w ∈ S := by
          intro w hw
          rw [Finset.mem_erase] at hw
          have := hw.2
          rw [mem_preimageFinset_iff] at this
          exact this
        -- Injekcja na obrazie: |dom| ≤ |codom (in S)|.
        have h1 := Finset.card_le_card_of_injOn (s := (preimageFinset u v S).erase v)
          (t := S) (f := contrMk u v) hmaps hinj
        exact Nat.add_le_add_right h1 1

/-- **Liczność pre-image (wariant gdy `[u] ∉ S`)**: `|π⁻¹(S)| ≤ |S|`.

Gdy klasa `[u] = [v]` nie należy do `S`, pre-image w `V` jest dokładnie
bijektywny z `S` (przez restrykcję bijekcji `V \ {v} ≃ ContrVertex u v`).

Dokładniej: jeśli `[u] ∉ S`, to `v ∉ π⁻¹(S)` (bo `[v] = [u] ∉ S`),
więc `π⁻¹(S) ⊆ V \ {v}`, gdzie `π` jest injekcją. -/
theorem preimageFinset_card_le_of_not_mem (u v : V)
    (S : Finset (ContrVertex u v)) (hnotMem : contrMk u v u ∉ S) :
    (preimageFinset u v S).card ≤ S.card := by
  classical
  -- v ∉ preimageFinset u v S
  have hvnot : v ∉ preimageFinset u v S := by
    rw [mem_preimageFinset_iff]
    rw [← contrMk_eq u v]
    exact hnotMem
  have hsub : (preimageFinset u v S : Set V) ⊆ {w | w ≠ v} := by
    intro w hw
    simp only [Set.mem_setOf_eq]
    intro heq
    apply hvnot
    rwa [heq] at hw
  -- Restrykcja contrMk do {w ≠ v} jest injekcją.
  have hinj : Set.InjOn (contrMk u v) (preimageFinset u v S : Set V) := by
    intro a ha b hb hab
    exact contrMk_injOn_compl_v u v (hsub ha) (hsub hb) hab
  have hmaps : ∀ w ∈ preimageFinset u v S, contrMk u v w ∈ S := by
    intro w hw; rwa [mem_preimageFinset_iff] at hw
  exact Finset.card_le_card_of_injOn (f := contrMk u v) hmaps hinj

/-- **Liczność pre-image (wariant gdy `[u] ∈ S`)**: `|π⁻¹(S)| ≤ |S| + 1`.

Gdy `[u] = [v] ∈ S`, pre-image klasy `[u]` to `{u, v}` (2 elementy),
podczas gdy każda inna klasa w `S` ma 1-elementowe włókno
(przez `contrMk_preimage_singleton`). -/
theorem preimageFinset_card_le_succ_of_mem (u v : V) (huv : u ≠ v)
    (S : Finset (ContrVertex u v)) :
    (preimageFinset u v S).card ≤ S.card + 1 :=
  preimageFinset_card_le u v huv S

end CardPreimage

/-! ### Lift Walk z `contrGraph G u v` do `G`

Aby udowodnić że `T = π⁻¹(S)` jest separatorem `G`, potrzebujemy
**przeciwwniosku**: jeśli `G - T` jest spójny (nie-separator), to
`(G/uv) - S` też jest spójny, sprzeczność. Wystarczy więc lift
spójności w przeciwnym kierunku: ścieżka w `G - T` ⇒ spacer w `G/uv - S`. -/

section WalkLift

variable [DecidableEq V]

/-- **Lift osiągalności (krok krawędziowy)**:
jeśli `[a], [b] ∉ T` (gdzie `T : Set (ContrVertex u v)`) i `G.Adj a b`,
to klasy `[a]` i `[b]` są osiągalne w grafie `(contrGraph G u v).induce Tᶜ`.

Idea: jeśli `[a] = [b]`, to z definicji refleksywne; w przeciwnym razie
mamy krawędź w `(contrGraph G u v).induce Tᶜ`. -/
theorem reachable_in_contrGraph_induce_of_adj (G : SimpleGraph V) (u v : V)
    (T : Set (ContrVertex u v))
    {a b : V} (ha : contrMk u v a ∉ T) (hb : contrMk u v b ∉ T)
    (hadj : G.Adj a b) :
    ((contrGraph G u v).induce Tᶜ).Reachable
      ⟨contrMk u v a, ha⟩ ⟨contrMk u v b, hb⟩ := by
  classical
  by_cases hcl : contrMk u v a = contrMk u v b
  · -- Klasy są równe — Reachable refleksywnie (po przekształceniu typów).
    refine ⟨?_⟩
    refine Walk.nil.copy rfl ?_
    apply Subtype.ext
    exact hcl
  · -- Klasy różne — istnieje krawędź.
    refine Adj.reachable ?_
    rw [induce_adj]
    exact contrGraph_adj_of_adj G u v hadj hcl

/-- **Lift osiągalności (Walk → Reachable)**:
spacer `p : G.Walk a b` w grafie `G` z założeniem że żaden wierzchołek
spaceru nie ma klasy w `T` podnosi się do osiągalności klas `[a]` i `[b]`
w `(contrGraph G u v).induce Tᶜ`. -/
theorem reachable_in_contrGraph_induce_of_walk (G : SimpleGraph V) (u v : V)
    (T : Set (ContrVertex u v))
    {a b : V} (p : G.Walk a b)
    (hsupp : ∀ w ∈ p.support, contrMk u v w ∉ T) :
    ((contrGraph G u v).induce Tᶜ).Reachable
      ⟨contrMk u v a, hsupp a p.start_mem_support⟩
      ⟨contrMk u v b, hsupp b p.end_mem_support⟩ := by
  classical
  -- Indukcja po p.
  induction p with
  | nil =>
    exact Reachable.refl _
  | @cons x y z hadj p' ih =>
    -- x = a (start), z = b (end). Krawędź x — y, dalej walk y — z.
    have hxnot : contrMk u v x ∉ T := hsupp x (by simp)
    have hynot : contrMk u v y ∉ T := hsupp y (by simp)
    have hsupp' : ∀ w ∈ p'.support, contrMk u v w ∉ T := by
      intro w hw; exact hsupp w (by simp [hw])
    -- Krok 1: [x] osiągalne z [y].
    have hxy := reachable_in_contrGraph_induce_of_adj G u v T hxnot hynot hadj
    -- Krok 2 (indukcyjnie): [y] osiągalne z [z].
    have hyz := ih hsupp'
    exact hxy.trans hyz

end WalkLift

/-! ### Walk-lift backward: walk w (G/uv) − T podnosi sie do walka w G − preimage(T)

Aby pokazac ze obraz separatora `S` w `G` daje separator w `G/uv`, potrzebujemy
**przeciwnego** kierunku niz `reachable_in_contrGraph_induce_of_walk`: walk w
`(contrGraph G u v).induce Tᶜ` daje walk w `G.induce ((contrMk u v)⁻¹' T)ᶜ`
laczacy **dowolnych** przedstawicieli klas. -/

section WalkLiftBackward

variable [DecidableEq V]

/-- **Walk-lift backward (krok krawedziowy)**: krawedz miedzy klasami `[a], [b]`
w `(contrGraph G u v).induce Tᶜ` daje walk w `G.induce ((contrMk u v)⁻¹' T)ᶜ`
miedzy **dowolnymi** przedstawicielami `a', b'` (`[a'] = [a]`, `[b'] = [b]`),
korzystajac z `huv : G.Adj u v` przy ewentualnej zmianie przedstawiciela. -/
theorem reachable_in_G_induce_of_contrAdj
    (G : SimpleGraph V) {u v : V} (huv : G.Adj u v)
    (T : Set (ContrVertex u v))
    {a' b' : V}
    (ha' : a' ∈ ((contrMk u v) ⁻¹' T)ᶜ)
    (hb' : b' ∈ ((contrMk u v) ⁻¹' T)ᶜ)
    (hadjC : (contrGraph G u v).Adj (contrMk u v a') (contrMk u v b')) :
    (G.induce ((contrMk u v) ⁻¹' T)ᶜ).Reachable
      ⟨a', ha'⟩ ⟨b', hb'⟩ := by
  classical
  -- contrGraph_adj_imp_exists daje (a, b) z [a] = [a'], [b] = [b'], G.Adj a b.
  obtain ⟨a, b, ha_eq, hb_eq, hab⟩ :=
    contrGraph_adj_imp_exists G u v hadjC
  -- Z [a] = [a']: a = a' lub (a = u ∧ a' = v) lub (a = v ∧ a' = u).
  have ha_alt : a = a' ∨ (a = u ∧ a' = v) ∨ (a = v ∧ a' = u) :=
    (contrMk_eq_iff u v a a').mp ha_eq
  have hb_alt : b = b' ∨ (b = u ∧ b' = v) ∨ (b = v ∧ b' = u) :=
    (contrMk_eq_iff u v b b').mp hb_eq
  -- Klucz: jezeli a ≠ a', potrzebujemy krawedzi a' -- a w G (czyli huv lub jej symetrii).
  -- Dla a = u, a' = v (lub odwrotnie), G.Adj u v daje krawedz.
  -- Wszystkie potencjalne wierzcholki {a, a', b, b'} musza miec klasy ∉ T.
  -- a' i b' sa juz ∉ preimage(T) z zalozenia.
  -- a ma klase = a', wiec [a] ∉ T, czyli a ∉ preimage(T). Podobnie b.
  have ha_pre : a ∈ ((contrMk u v) ⁻¹' T)ᶜ := by
    show contrMk u v a ∉ T
    rw [ha_eq]
    exact ha'
  have hb_pre : b ∈ ((contrMk u v) ⁻¹' T)ᶜ := by
    show contrMk u v b ∉ T
    rw [hb_eq]
    exact hb'
  -- Najpierw walk a' -> a, a -> b, b -> b'.
  -- a' = a: refl. Inaczej: krawedz huv lub jej symetrii.
  have step1 : (G.induce ((contrMk u v) ⁻¹' T)ᶜ).Reachable
      ⟨a', ha'⟩ ⟨a, ha_pre⟩ := by
    rcases ha_alt with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Reachable.refl _
    · -- a = u, a' = v: krawedz huv.symm.
      refine Adj.reachable ?_
      rw [induce_adj]
      exact huv.symm
    · -- a = v, a' = u: krawedz huv.
      refine Adj.reachable ?_
      rw [induce_adj]
      exact huv
  have step2 : (G.induce ((contrMk u v) ⁻¹' T)ᶜ).Reachable
      ⟨a, ha_pre⟩ ⟨b, hb_pre⟩ := by
    refine Adj.reachable ?_
    rw [induce_adj]
    exact hab
  have step3 : (G.induce ((contrMk u v) ⁻¹' T)ᶜ).Reachable
      ⟨b, hb_pre⟩ ⟨b', hb'⟩ := by
    rcases hb_alt with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Reachable.refl _
    · refine Adj.reachable ?_
      rw [induce_adj]
      exact huv
    · refine Adj.reachable ?_
      rw [induce_adj]
      exact huv.symm
  exact step1.trans (step2.trans step3)

/-- **Walk-lift backward (Reachable → Reachable)**: jezeli klasy `x, y` sa
`Reachable` w `(contrGraph G u v).induce Tᶜ`, to dowolni przedstawiciele `a` (`[a] = x`)
i `b` (`[b] = y`) sa `Reachable` w `G.induce ((contrMk u v) ⁻¹' T)ᶜ`. -/
theorem reachable_in_G_induce_of_contrReachable
    (G : SimpleGraph V) {u v : V} (huv : G.Adj u v)
    (T : Set (ContrVertex u v))
    {x y : ContrVertex u v}
    (hx : x ∉ T) (hy : y ∉ T)
    (hxy : ((contrGraph G u v).induce Tᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩)
    {a b : V}
    (ha_pre : a ∈ ((contrMk u v) ⁻¹' T)ᶜ)
    (hb_pre : b ∈ ((contrMk u v) ⁻¹' T)ᶜ)
    (ha_eq : contrMk u v a = x) (hb_eq : contrMk u v b = y) :
    (G.induce ((contrMk u v) ⁻¹' T)ᶜ).Reachable
      ⟨a, ha_pre⟩ ⟨b, hb_pre⟩ := by
  classical
  -- Strategia: indukcja po Walk uzyskanym z Reachable.
  -- Aby uniknac problemow z dependent-types Walk z subtypeami, wprowadzamy
  -- pomocnicze ogolne stwierdzenie po xs ys : ContrVertex.
  -- Generalizujemy hipotezy zaleznosciowe na xs i ys.
  obtain ⟨p⟩ := hxy
  -- Generalizujemy: dla dowolnych Subtype xs ys i walka p, twierdzenie zachodzi.
  suffices hmain : ∀ (xs ys : (Tᶜ : Set (ContrVertex u v)))
      (_ : ((contrGraph G u v).induce Tᶜ).Walk xs ys)
      {a b : V}
      (ha_pre : a ∈ ((contrMk u v) ⁻¹' T)ᶜ)
      (hb_pre : b ∈ ((contrMk u v) ⁻¹' T)ᶜ)
      (_ : contrMk u v a = xs.val) (_ : contrMk u v b = ys.val),
      (G.induce ((contrMk u v) ⁻¹' T)ᶜ).Reachable
        ⟨a, ha_pre⟩ ⟨b, hb_pre⟩ by
    exact hmain ⟨x, hx⟩ ⟨y, hy⟩ p ha_pre hb_pre ha_eq hb_eq
  intro xs ys p
  induction p with
  | nil =>
    intro a b ha_pre hb_pre ha_eq hb_eq
    -- xs = ys, czyli ich val sa rowne.
    have hclEq : contrMk u v a = contrMk u v b := by
      rw [ha_eq, hb_eq]
    rcases (contrMk_eq_iff u v a b).mp hclEq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Reachable.refl _
    · refine Adj.reachable ?_
      rw [induce_adj]
      exact huv
    · refine Adj.reachable ?_
      rw [induce_adj]
      exact huv.symm
  | @cons xs2 ys2 zs2 hadj p' ih =>
    intro a b ha_pre hb_pre ha_eq hb_eq
    -- Wezmy przedstawiciela m klasy ys2.val.
    obtain ⟨m, hm_eq⟩ := contrMk_surjective u v ys2.val
    have hm_pre : m ∈ ((contrMk u v) ⁻¹' T)ᶜ := by
      show contrMk u v m ∉ T
      rw [hm_eq]
      exact ys2.property
    rw [induce_adj] at hadj
    have hadj_xs_ys : (contrGraph G u v).Adj xs2.val ys2.val := hadj
    have hadj_repr :
        (contrGraph G u v).Adj (contrMk u v a) (contrMk u v m) := by
      rw [ha_eq, hm_eq]
      exact hadj_xs_ys
    have step1 : (G.induce ((contrMk u v) ⁻¹' T)ᶜ).Reachable
        ⟨a, ha_pre⟩ ⟨m, hm_pre⟩ :=
      reachable_in_G_induce_of_contrAdj G huv T ha_pre hm_pre hadj_repr
    have step2 : (G.induce ((contrMk u v) ⁻¹' T)ᶜ).Reachable
        ⟨m, hm_pre⟩ ⟨b, hb_pre⟩ :=
      ih hm_pre hb_pre hm_eq hb_eq
    exact step1.trans step2

end WalkLiftBackward

/-! ### Lift separatorów: jeśli G/uv ma separator |S|≤2, to G ma separator |T|≤3

W tej sekcji pracujemy z `Set` (nie `Finset`), aby uniknąć potrzeby
`Fintype (ContrVertex u v)` w sygnaturach. Liczność jest stosowana
osobno (przez bijekcje / pre-image). -/

section SeparatorLift

variable [DecidableEq V]

/-- **Lift separatora kontrakcji**: jeśli `(G - T_V)` jest spójny w `G`
(gdzie `T_V = π⁻¹(T_C) ⊆ V`), to `(G/uv - T_C)` też jest spójny.

Innymi słowy: jeśli zbiór `T_V` w `V` nie jest separatorem `G`, to zbiór
klas `T_C` w `V/uv` (taki że `T_V = π⁻¹(T_C)`) nie jest separatorem `G/uv`. -/
theorem contrGraph_induce_connected_of_induce_connected
    (G : SimpleGraph V) (u v : V) (T : Set (ContrVertex u v))
    (hG : (G.induce ((contrMk u v) ⁻¹' T)ᶜ).Connected) :
    ((contrGraph G u v).induce Tᶜ).Connected := by
  classical
  -- Niepustość: istnieje co najmniej jeden wierzchołek poza S w ContrVertex.
  have hne_G : Nonempty (((contrMk u v) ⁻¹' T)ᶜ : Set V) := hG.nonempty
  obtain ⟨w, hw⟩ := hne_G
  have hwnot : contrMk u v w ∉ T := hw
  haveI : Nonempty (Tᶜ : Set (ContrVertex u v)) :=
    ⟨⟨contrMk u v w, hwnot⟩⟩
  refine Connected.mk ?_
  -- Pokażemy: dowolne dwie klasy x, y ∈ T^c są osiągalne.
  intro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨a, rfl⟩ := contrMk_surjective u v x
  obtain ⟨b, rfl⟩ := contrMk_surjective u v y
  have hax : contrMk u v a ∉ T := hx
  have hby : contrMk u v b ∉ T := hy
  -- Z hG: a, b są osiągalne w G - T_V.
  have hapre : a ∈ (((contrMk u v) ⁻¹' T)ᶜ : Set V) := hax
  have hbpre : b ∈ (((contrMk u v) ⁻¹' T)ᶜ : Set V) := hby
  have hreach :
      (G.induce (((contrMk u v) ⁻¹' T)ᶜ : Set V)).Reachable
        ⟨a, hapre⟩ ⟨b, hbpre⟩ := hG.preconnected _ _
  obtain ⟨p⟩ := hreach
  -- Mapujemy walk z induce do G.
  let f : (G.induce (((contrMk u v) ⁻¹' T)ᶜ : Set V)) →g G :=
    (Embedding.induce _).toHom
  let p' : G.Walk a b := p.map f
  -- Wszystkie wierzchołki p' są poza T_V = π⁻¹(T).
  have hsupp : ∀ w ∈ p'.support, contrMk u v w ∉ T := by
    intro w hw
    show contrMk u v w ∉ T
    have hsubt : ∀ x ∈ p.support, (x : V) ∉ ((contrMk u v) ⁻¹' T) :=
      fun x _ => x.2
    have hsupEq : p'.support = List.map (⇑f) p.support := Walk.support_map f p
    rw [hsupEq, List.mem_map] at hw
    obtain ⟨x, hxsup, hxeq⟩ := hw
    have hh := hsubt x hxsup
    rw [← hxeq]
    exact hh
  exact reachable_in_contrGraph_induce_of_walk G u v T p' hsupp

/-- **Lift spojnosci backward**: jezeli `((contrGraph G u v).induce Tᶜ)` jest
spojny i istnieje wierzcholek `w0 ∈ V` z `[w0] ∉ T`, to `(G.induce ((contrMk u v)⁻¹' T)ᶜ)`
jest spojny.

Innymi slowy: spojnosc grafu po kontrakcji daje spojnosc grafu przed kontrakcja
po usunieciu preimage'a separatora. To jest **kontrapozycja** uzywana w dowodzie
backward Diestel 3.2.2 (jezeli G jest niespojny po S, to G/uv jest niespojny po image S). -/
theorem induce_connected_of_contrGraph_induce_connected
    (G : SimpleGraph V) {u v : V} (huv : G.Adj u v)
    (T : Set (ContrVertex u v))
    (hC : ((contrGraph G u v).induce Tᶜ).Connected) :
    (G.induce ((contrMk u v) ⁻¹' T)ᶜ).Connected := by
  classical
  -- Niepustosc: istnieje co najmniej jeden Subtype w G \ preimage(T).
  obtain ⟨⟨c, hc⟩⟩ := hC.nonempty
  -- Przedstawiciel `c0` klasy `c`.
  obtain ⟨c0, hc0_eq⟩ := contrMk_surjective u v c
  have hc0_pre : c0 ∈ ((contrMk u v) ⁻¹' T)ᶜ := by
    show contrMk u v c0 ∉ T
    rw [hc0_eq]
    exact hc
  haveI : Nonempty (((contrMk u v) ⁻¹' T)ᶜ : Set V) := ⟨⟨c0, hc0_pre⟩⟩
  refine Connected.mk ?_
  intro ⟨a, ha_pre⟩ ⟨b, hb_pre⟩
  -- ha_pre : a ∈ preimage(T)ᶜ; podobnie hb_pre.
  have ha_T : contrMk u v a ∉ T := ha_pre
  have hb_T : contrMk u v b ∉ T := hb_pre
  -- Klasy [a], [b] sa polaczone w (contrGraph G u v).induce Tᶜ.
  have hReachC :
      ((contrGraph G u v).induce Tᶜ).Reachable
        ⟨contrMk u v a, ha_T⟩ ⟨contrMk u v b, hb_T⟩ :=
    hC.preconnected _ _
  exact reachable_in_G_induce_of_contrReachable G huv T
    ha_T hb_T hReachC ha_pre hb_pre rfl rfl

/-- **Kontrapozycja**: jeśli `(G/uv - T)` NIE jest spójny, to `(G - π⁻¹(T))`
NIE jest spójny. -/
theorem induce_disconnected_of_contrGraph_induce_disconnected
    (G : SimpleGraph V) (u v : V) (T : Set (ContrVertex u v))
    (hcontr : ¬ ((contrGraph G u v).induce Tᶜ).Connected) :
    ¬ (G.induce ((contrMk u v) ⁻¹' T)ᶜ).Connected :=
  fun hG => hcontr (contrGraph_induce_connected_of_induce_connected G u v T hG)

end SeparatorLift

/-! ### Konsekwencja: forma 3-spójności w grafie po kontrakcji -/

section ContrThreeConnected

variable [Fintype V] [DecidableEq V]

/-- **Pomocniczy lemat o równości zbiorów**: dla `S : Finset V`,
`(↑S : Set V)ᶜ = (↑(Finset.univ \ S) : Set V)`. Pozwala przejść między
notacją Set (kompatybilną z naszymi lematami) a Finset (używaną w
`IsVertexConnected`). -/
theorem set_compl_finset_eq_univ_sdiff
    (S : Finset V) :
    ((↑S : Set V))ᶜ = (↑(Finset.univ \ S) : Set V) := by
  ext x
  simp

/-- **Główny lemat translacji (3-spójność kontrakcji)**: jeśli `G` jest 3-spójny
i `(G/uv)` ma separator `S : Finset` rozmiaru `≤ 2`, to klasa kontraktowanej
krawędzi `[u] = [v]` musi być w `S`, oraz `|S| = 2`.

Dowód: pre-image `T = preimageFinset u v S` jest separatorem `G`
(z `induce_disconnected_of_contrGraph_induce_disconnected`).
Z 3-spójności `G`: dla `|T| < 3` graf `G - T` jest spójny.
Więc `|T| ≥ 3`. A `|T| ≤ |S| + 1` (z `preimageFinset_card_le`).
Stąd `|S| ≥ 2`, łącząc z `|S| ≤ 2`: `|S| = 2`.
Co więcej, gdyby `[u] ∉ S`, to `|T| ≤ |S| = 2 < 3` (z
`preimageFinset_card_le_of_not_mem`) — sprzeczność.

Ten lemat jest **kluczowym wyjściem do dowodu Diestel 3.2.1**: przy by_contra
"dla każdej krawędzi G/uv nie 3-spójny", separator zawsze ma postać
`S = {[u], [w_uv]}` dla pewnego `w_uv ∈ V`, więc `T = {u, v, w_uv}`. -/
theorem contrSeparator_must_contain_class
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v)
    (h3 : G.IsKConnected 3)
    (S : Finset (ContrVertex u v))
    (hSize : S.card ≤ 2)
    (hSep : ¬ ((contrGraph G u v).induce
      ((↑S : Set (ContrVertex u v)))ᶜ).Connected) :
    contrMk u v u ∈ S ∧ S.card = 2 := by
  classical
  haveI hntV : Nontrivial V := ⟨u, v, huv⟩
  -- T = preimageFinset u v S, separator G (Set V).
  have hGsep_set : ¬ (G.induce
      ((contrMk u v ⁻¹' (↑S : Set (ContrVertex u v)))ᶜ : Set V)).Connected :=
    induce_disconnected_of_contrGraph_induce_disconnected G u v _ hSep
  -- Pokażmy że (preimageFinset u v S : Set V) = contrMk u v ⁻¹' ↑S.
  have hpreEq : (preimageFinset u v S : Set V) =
      contrMk u v ⁻¹' (↑S : Set (ContrVertex u v)) := by
    ext w
    simp [mem_preimageFinset_iff]
  -- Przekonwertuj separator do języka Finset.univ \ preimageFinset.
  have hGsep : ¬ (G.induce
      ((↑(Finset.univ \ preimageFinset u v S) : Set V))).Connected := by
    rw [← set_compl_finset_eq_univ_sdiff, hpreEq]
    exact hGsep_set
  -- Z 3-spójności G: każdy zbiór |T| < 3 daje spójny G - T.
  have hvc : G.IsVertexConnected 3 := h3.isVertexConnected
  refine ⟨?_, ?_⟩
  · -- Najpierw [u] ∈ S: jeśli [u] ∉ S, to |T| ≤ |S| ≤ 2 < 3, więc G-T spójny — sprzeczność.
    by_contra huinS
    have hTcard : (preimageFinset u v S).card ≤ 2 :=
      le_trans (preimageFinset_card_le_of_not_mem u v S huinS) hSize
    have hconn := hvc.2 (preimageFinset u v S) (by omega)
    exact hGsep hconn
  · -- Następnie |S| = 2: jeśli S.card ≠ 2, to S.card ≤ 1 (bo S.card ≤ 2).
    by_contra hSne
    have hScard : S.card ≤ 1 := by omega
    have hTcard : (preimageFinset u v S).card ≤ 2 := by
      calc (preimageFinset u v S).card
          ≤ S.card + 1 := preimageFinset_card_le u v huv S
        _ ≤ 1 + 1 := Nat.add_le_add_right hScard 1
        _ = 2 := by ring
    have hconn := hvc.2 (preimageFinset u v S) (by omega)
    exact hGsep hconn

/-! ### Ekstrakcja świadka separatora w `G`

Z `contrSeparator_must_contain_class` wiemy że separator `S` w `G/uv` to
`{[u], C_z}` dla pewnej klasy `C_z ≠ [u]`. Ekstrakcja: istnieje `z ∈ V`
z `[z] = C_z` (więc `z ≠ u`, `z ≠ v`), taki że `{u, v, z}` jest separatorem `G`. -/

/-- **Ekstrakcja świadka**: dla 3-spójnego `G` i separatora `S` w `G/uv` z `|S| ≤ 2`,
istnieje wierzchołek `z ∈ V` z `z ≠ u`, `z ≠ v`, oraz `{u, v, z}` jest separatorem `G`
(tzn. `G - {u,v,z}` nie jest spójny).

Dowód: z `contrSeparator_must_contain_class` mamy `[u] ∈ S` i `|S| = 2`. Wybieramy
drugi element `C_z ∈ S`, `C_z ≠ [u]`. Z surjekcji `contrMk` wybieramy `z ∈ V`
z `[z] = C_z`. Z `[z] ≠ [u]` mamy `z ≠ u` (bo `[u] = [u]`) i `z ≠ v` (bo `[v] = [u]`).
Pre-image `S` to `{u, v, z}` (rozmiar 3), a `S` jako separator `G/uv` daje przez
`induce_disconnected_of_contrGraph_induce_disconnected` separator `{u,v,z}` w `G`. -/
theorem exists_witness_separator
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v)
    (h3 : G.IsKConnected 3)
    (S : Finset (ContrVertex u v))
    (hSize : S.card ≤ 2)
    (hSep : ¬ ((contrGraph G u v).induce
      ((↑S : Set (ContrVertex u v)))ᶜ).Connected) :
    ∃ z : V, z ≠ u ∧ z ≠ v ∧
      ¬ (G.induce ((↑({u, v, z} : Finset V) : Set V))ᶜ).Connected := by
  classical
  haveI : Nontrivial V := ⟨u, v, huv⟩
  obtain ⟨huInS, hScard⟩ := contrSeparator_must_contain_class G huv h3 S hSize hSep
  -- Wybierz drugi element S.
  -- S = {[u], Cz} z |S| = 2; istnieje Cz ∈ S, Cz ≠ [u].
  have hexCz : ∃ Cz ∈ S, Cz ≠ contrMk u v u := by
    -- Sub-set S \ {[u]} ma kardynał 1.
    have h1 : (S.erase (contrMk u v u)).card = 1 := by
      rw [Finset.card_erase_of_mem huInS, hScard]
    have h1ne : (S.erase (contrMk u v u)).Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨Cz, hCz⟩ := h1ne
    rw [Finset.mem_erase] at hCz
    exact ⟨Cz, hCz.2, hCz.1⟩
  obtain ⟨Cz, hCzInS, hCzNeU⟩ := hexCz
  -- Z surjekcji contrMk: istnieje z ∈ V z [z] = Cz.
  obtain ⟨z, hzEq⟩ := contrMk_surjective u v Cz
  -- z ≠ u: gdyby z = u, to [z] = [u] = Cz, ale Cz ≠ [u] — sprzeczność.
  have hzNeU : z ≠ u := by
    intro hzu; subst hzu
    exact hCzNeU hzEq.symm
  -- z ≠ v: gdyby z = v, to [z] = [v] = [u] = Cz — sprzeczność.
  have hzNeV : z ≠ v := by
    intro hzv; subst hzv
    apply hCzNeU
    rw [← hzEq, contrMk_eq]
  refine ⟨z, hzNeU, hzNeV, ?_⟩
  -- Pokażmy że {u, v, z} jest separatorem G.
  -- Krok: G - π⁻¹(S) nie jest spójny (bo S jest separatorem G/uv).
  have hGsep_set : ¬ (G.induce
      ((contrMk u v ⁻¹' (↑S : Set (ContrVertex u v)))ᶜ : Set V)).Connected :=
    induce_disconnected_of_contrGraph_induce_disconnected G u v _ hSep
  -- Pokażmy że contrMk u v ⁻¹' ↑S = {u, v, z} jako Set V.
  have hpreSet : (contrMk u v ⁻¹' (↑S : Set (ContrVertex u v)) : Set V) =
      ((↑({u, v, z} : Finset V) : Set V)) := by
    ext w
    constructor
    · intro hw
      -- [w] ∈ S, S = {[u], Cz}, więc [w] = [u] (czyli w ∈ {u,v}) lub [w] = Cz = [z].
      simp only [Set.mem_preimage, Finset.mem_coe] at hw
      have : contrMk u v w = contrMk u v u ∨ contrMk u v w = Cz := by
        -- S = {[u]} ∪ {Cz} (jako Finset, wykorzystujemy |S| = 2 i [u], Cz ∈ S, [u] ≠ Cz).
        -- Pokażmy: S = {contrMk u v u, Cz}.
        have hS_eq : S = ({contrMk u v u, Cz} : Finset _) := by
          have hsub₁ : ({contrMk u v u, Cz} : Finset _) ⊆ S := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact huInS
            · exact hCzInS
          have hcard₁ : ({contrMk u v u, Cz} : Finset _).card = 2 := by
            rw [Finset.card_insert_of_notMem (by
              simp [Finset.mem_singleton, Ne.symm hCzNeU]),
              Finset.card_singleton]
          exact (Finset.eq_of_subset_of_card_le hsub₁ (by rw [hcard₁, hScard])).symm
        rw [hS_eq] at hw
        rw [Finset.mem_insert, Finset.mem_singleton] at hw
        exact hw
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rcases this with h1 | h2
      · -- [w] = [u] → w = u ∨ w = v.
        rw [contrMk_eq_u_iff] at h1
        rcases h1 with rfl | rfl
        · left; rfl
        · right; left; rfl
      · -- [w] = Cz = [z] → w = z (gdy z ≠ u,v: wtedy unikalny przedstawiciel).
        rw [← hzEq] at h2
        rw [contrMk_preimage_singleton u v hzNeU hzNeV] at h2
        right; right; exact h2
    · intro hw
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw
      simp only [Set.mem_preimage, Finset.mem_coe]
      rcases hw with hwu | hwv | hwz
      · rw [hwu]; exact huInS
      · -- w = v: [v] = [u] ∈ S.
        rw [hwv]
        have : contrMk u v v = contrMk u v u := (contrMk_eq u v).symm
        rw [this]; exact huInS
      · rw [hwz, hzEq]; exact hCzInS
  rw [hpreSet] at hGsep_set
  exact hGsep_set

end ContrThreeConnected

/-! ### Lematy o stopniu w 3-spójnym grafie

Te lematy są ogólnymi konsekwencjami 3-spójności (deg ≥ 3) — używane w
finalnym dowodzie Diestel 3.2.1 (każdy wierzchołek separatora ma sąsiada
poza separatorem). -/

section DegreeKConnected

variable [Fintype V] [DecidableEq V]

/-- **Stopień ograniczenie z dołu z $k$-spójności**: w $k$-spójnym grafie $G$
każdy wierzchołek $v$ ma $G.degree(v) \ge k$.

Dowód: nierówność Whitney'a daje $\kappa(G) \le \delta(G) \le \deg(v)$. -/
theorem isKConnected_le_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nontrivial V] {k : ℕ} (h : G.IsKConnected k) (v : V) :
    k ≤ G.degree v := by
  have h1 : k ≤ G.minDegree := le_trans h (vertexConnectivity_le_minDegree G)
  exact le_trans h1 (G.minDegree_le_degree v)

/-- **Każdy wierzchołek separatora ma sąsiada na zewnątrz**: jeśli $G$ jest
3-spójny, $T \subseteq V$ z $|T| \le 3$ i $t \in T$, to $t$ ma sąsiada w $V \setminus T$
(o ile $|T| \le 3$ — dla większych $T$ stwierdzenie staje się trywialnie fałszywe).

Dowód: $\deg_G(t) \ge 3$ z 3-spójności. Sąsiedzi $t$ to zbiór rozmiaru $\ge 3$.
Gdyby wszyscy byli w $T \setminus \{t\}$, to $|T \setminus \{t\}| \le 2 < 3$ —
sprzeczność. -/
theorem exists_neighbor_outside_separator
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V]
    (h3 : G.IsKConnected 3)
    {T : Finset V} (hTcard : T.card ≤ 3)
    {t : V} (htInT : t ∈ T) :
    ∃ w : V, w ∉ T ∧ G.Adj t w := by
  classical
  -- Zbiór sąsiadów t ma rozmiar ≥ 3.
  have hdeg : 3 ≤ G.degree t := isKConnected_le_degree G h3 t
  -- G.neighborFinset t — Finset wierzchołków sąsiadujących z t.
  -- |neighborFinset t| = G.degree t.
  have hcard : 3 ≤ (G.neighborFinset t).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hdeg
  -- Pokazujemy: istnieje w ∈ neighborFinset t z w ∉ T.
  by_contra hAll
  -- hAll: ¬ ∃ w, w ∉ T ∧ G.Adj t w → ∀ w, w ∉ T → ¬ G.Adj t w.
  have hAll' : ∀ w, w ∉ T → ¬ G.Adj t w := by
    intro w hw hadj; exact hAll ⟨w, hw, hadj⟩
  -- Czyli każdy sąsiad t jest w T.
  -- Czyli neighborFinset t ⊆ T.
  have hsub : G.neighborFinset t ⊆ T := by
    intro w hw
    rw [G.mem_neighborFinset] at hw
    by_contra hwt
    exact hAll' w hwt hw
  -- Co więcej, t ∉ neighborFinset t (loopless), więc neighborFinset t ⊆ T.erase t.
  have hsub' : G.neighborFinset t ⊆ T.erase t := by
    intro w hw
    rw [Finset.mem_erase]
    refine ⟨?_, hsub hw⟩
    rw [G.mem_neighborFinset] at hw
    intro hwt; subst hwt; exact G.irrefl hw
  -- |T.erase t| ≤ |T| - 1 ≤ 2 < 3, sprzeczność.
  have herase_card : (T.erase t).card ≤ 2 := by
    rw [Finset.card_erase_of_mem htInT]
    omega
  have : (G.neighborFinset t).card ≤ 2 :=
    le_trans (Finset.card_le_card hsub') herase_card
  omega

end DegreeKConnected

/-! ### Ekstrakcja separatora z negacji 3-spójności

Lemat pomocniczy: jeśli graf NIE jest 3-spójny (a ma ≥ 4 wierzchołków), to istnieje
separator rozmiaru ≤ 2. Konieczne do dowodu Diestel 3.2.1: by_contra zakłada
że dla każdej krawędzi `uv`, `G/uv` nie jest 3-spójny → ekstrakcja separatora `S`. -/

section ExtractSeparator

variable [Fintype V] [DecidableEq V]

/-- **Ekstrakcja separatora z negacji 3-spójności**: jeśli graf $G$ ma $\ge 4$
wierzchołków i NIE jest 3-spójny, to istnieje zbiór $S$ z $|S| \le 2$ taki że
$G - S$ nie jest spójny.

Dowód: $\neg \mathrm{IsKConnected}\,3$ znaczy $\kappa(G) < 3$, czyli $\kappa(G) \le 2$.
Z definicji $\kappa$ jako $\sup \{k : G.\mathrm{IsVertexConnected}\,k\}$:
$G.\mathrm{IsVertexConnected}\,3$ jest fałszywe. Z definicji $\mathrm{IsVertexConnected}$:
albo $|V| \le 3$ (sprzeczność z założeniem), albo $\exists S, |S| < 3$
i $\neg (G-S).\mathrm{Connected}$. -/
theorem not_isKConnected_three_extract
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 4 ≤ Fintype.card V)
    (h : ¬ G.IsKConnected 3) :
    ∃ S : Finset V, S.card ≤ 2 ∧
      ¬ (G.induce ((↑S : Set V))ᶜ).Connected := by
  classical
  haveI : Nontrivial V := by
    rw [← Fintype.one_lt_card_iff_nontrivial]
    omega
  -- ¬ IsKConnected 3 = ¬ (3 ≤ vertexConnectivity G).
  unfold IsKConnected at h
  -- h : ¬ 3 ≤ G.vertexConnectivity, czyli G.vertexConnectivity < 3.
  have hlt : G.vertexConnectivity < 3 := Nat.lt_of_not_le h
  -- Z spec: G.IsVertexConnected vertexConnectivity. Czyli IsVertexConnected ≤ 2.
  -- Pokazujemy że IsVertexConnected 3 jest fałsz.
  by_contra hAll
  -- hAll : ¬ ∃ S, S.card ≤ 2 ∧ ¬ Connected
  -- Pokazujemy IsVertexConnected 3.
  have h3vc : G.IsVertexConnected 3 := by
    refine ⟨by omega, fun S hS => ?_⟩
    by_contra hC
    apply hAll
    refine ⟨S, by omega, ?_⟩
    -- Trzeba przejść z (univ \ S) do (↑S)ᶜ.
    rwa [← set_compl_finset_eq_univ_sdiff] at hC
  -- Z h3vc : 3 ≤ vertexConnectivity G — sprzeczność z h.
  have h3le : 3 ≤ G.vertexConnectivity :=
    le_vertexConnectivity_of_isVertexConnected G h3vc
  omega

end ExtractSeparator

/-! ### Lematy o licznosci wierzcholkow w 3-spojnym grafie

Phase B.3a Diestel 3.2.1: aby zalozyc istnienie wierzcholka spoza
$\{u,v,w\}$ w by_contra, potrzebujemy $|V| \ge 5$. Wynika to z
$|V| \ge 4$ (3-spojnosc) plus $G \ne K^4$.

Lematy:
* `isKConnected_three_card_ge_four`: 3-spojnosc implikuje $|V| \ge 4$.
* `isKConnected_three_card_eq_four_iff_K4`: 3-spojnosc + $|V| = 4$
  wymusza $G \simeq K^4$ (kazdy wierzcholek ma stopien dokladnie 3).
* `isKConnected_three_not_K4_card_ge_five`: konsekwencja powyzszych. -/

section CardKConnected

variable [Fintype V] [DecidableEq V]

/-- **Liczba wierzcholkow w grafie 3-spojnym**: jesli $G$ jest 3-spojny,
to $|V(G)| \ge 4$.

Dowod: $\mathrm{IsKConnected}\,3 = (3 \le \kappa(G))$, gdzie
$\kappa(G) = \sup\{k : G.\mathrm{IsVertexConnected}\,k\}$. Dla kazdego $k$ w tym
zbiorze, definicja wymaga $k < |V|$. Stad sup $\le |V| - 1$, a $3 \le \mathrm{sup}$
daje $|V| \ge 4$. -/
theorem isKConnected_three_card_ge_four
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.IsKConnected 3) :
    4 ≤ Fintype.card V := by
  classical
  by_contra hc
  -- hc : ¬ 4 ≤ Fintype.card V, czyli Fintype.card V < 4
  have hc : Fintype.card V < 4 := Nat.lt_of_not_le hc
  unfold IsKConnected at h
  unfold vertexConnectivity at h
  -- h : 3 ≤ sSup {k | IsVertexConnected k}
  rcases (Set.eq_empty_or_nonempty {k : Nat | G.IsVertexConnected k}) with hempty | hne
  · -- Zbior pusty: sSup ∅ = 0, sprzeczne z 3 ≤ ...
    rw [hempty] at h; simp at h
  · -- Zbior niepusty: kazdy k ≤ |V| - 1, czyli sup ≤ |V| - 1
    have hsup : sSup {k : Nat | G.IsVertexConnected k} ≤ Fintype.card V - 1 := by
      apply csSup_le hne
      intro b ⟨hb, _⟩
      omega
    omega

/-- **3-spojnosc na 4 wierzcholkach wymusza $K^4$**: jesli $G$ jest 3-spojny
i $|V(G)| = 4$, to $G \simeq K^4$ (graf pelny na 4 wierzcholkach).

Dowod (Diestel str. 45):
1. Z 3-spojnosci $\deg_G(v) \ge 3$ dla kazdego $v$ (Whitney $\kappa \le \delta$).
2. Na 4 wierzcholkach $\deg_G(v) \le |V| - 1 = 3$.
3. Stad $\deg_G(v) = 3$, czyli $v$ jest sasiadem kazdego $\ne v$.
4. To znaczy $G = \top$, a $V \simeq \mathrm{Fin}\,4$ daje izomorfizm grafow. -/
theorem isKConnected_three_card_eq_four_iff_K4
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.IsKConnected 3) (hcard : Fintype.card V = 4) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) := by
  classical
  haveI : Nontrivial V := by
    rw [← Fintype.one_lt_card_iff_nontrivial]; omega
  -- Krok 1: kazdy v ma deg = 3 (≥ 3 z 3-spojnosci, ≤ 3 z |V| = 4).
  have hdeg_ge : ∀ v : V, 3 ≤ G.degree v :=
    fun v => isKConnected_le_degree G h3 v
  have hdeg_le : ∀ v : V, G.degree v ≤ 3 := by
    intro v
    have := G.degree_lt_card_verts v
    omega
  have hdeg_eq : ∀ v : V, G.degree v = 3 :=
    fun v => le_antisymm (hdeg_le v) (hdeg_ge v)
  -- Krok 2: G = ⊤ (kazdy a ≠ b sasiaduje).
  have hGeq : G = (⊤ : SimpleGraph V) := by
    ext a b
    simp only [SimpleGraph.top_adj]
    refine ⟨fun hab => G.ne_of_adj hab, fun hab => ?_⟩
    -- Pokaz: G.Adj a b. Strategia: neighborFinset a = univ.erase a.
    have hcardN : (G.neighborFinset a).card = 3 := by
      rw [G.card_neighborFinset_eq_degree, hdeg_eq]
    have hsub : G.neighborFinset a ⊆ Finset.univ.erase a := by
      intro w hw
      rw [Finset.mem_erase, G.mem_neighborFinset] at *
      exact ⟨(G.ne_of_adj hw).symm, Finset.mem_univ _⟩
    have hcardE : (Finset.univ.erase a : Finset V).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega
    have heq : G.neighborFinset a = Finset.univ.erase a :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← G.mem_neighborFinset, heq, Finset.mem_erase]
    exact ⟨hab.symm, Finset.mem_univ _⟩
  -- Krok 3: konstrukcja V ≃ Fin 4 → izomorfizm grafow pelnych.
  let e : V ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  have iso_top : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin 4)) := by
    rw [show (⊤ : SimpleGraph V) = SimpleGraph.completeGraph V from
          (SimpleGraph.completeGraph_eq_top V).symm,
        show (⊤ : SimpleGraph (Fin 4)) = SimpleGraph.completeGraph (Fin 4) from
          (SimpleGraph.completeGraph_eq_top (Fin 4)).symm]
    exact SimpleGraph.Iso.completeGraph e
  exact ⟨hGeq ▸ iso_top⟩

/-- **3-spojnosc + $G \ne K^4$ implikuje $|V| \ge 5$**: bezposrednia konsekwencja
`isKConnected_three_card_ge_four` + `isKConnected_three_card_eq_four_iff_K4`.

Dowod: $|V| \ge 4$ (1). Gdyby $|V| = 4$, to $G \simeq K^4$ (2), sprzeczne z zalozeniem.
Stad $|V| > 4$, czyli $|V| \ge 5$.

To kluczowe zalozenie cardinality dla Phase B.3 dowodu Diestel 3.2.1: by_contra
w glownym dowodzie konstruuje wierzcholek $w \notin \{u, v\}$ taki ze $\{u,v,w\}$
jest separatorem; nastepnie do uzyskania sprzecznosci potrzebujemy istnienia
co najmniej jednego wierzcholka $\notin \{u, v, w\}$. -/
theorem isKConnected_three_not_K4_card_ge_five
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.IsKConnected 3)
    (hnK4 : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4)))) :
    5 ≤ Fintype.card V := by
  have h4 : 4 ≤ Fintype.card V := isKConnected_three_card_ge_four G h3
  rcases Nat.lt_or_ge 4 (Fintype.card V) with hgt | hle
  · omega
  · -- |V| = 4 → G ≃ K^4 → sprzecznosc z hnK4.
    exfalso
    apply hnK4
    exact isKConnected_three_card_eq_four_iff_K4 G h3 (le_antisymm hle h4)

end CardKConnected

/-! ### Phase B.3b.1: infrastruktura komponent indukowanych

Dla finalnego argumentu sprzecznosci Diestel 3.2.1 (Phase B.3b) potrzebujemy
miec sposob mowienia o "rozmiarze minimalnej komponenty grafu G - T" dla
roznych zbiorow separatorowych $T = \{x,y,z\}$.

Konwencja: zamiast pracowac z `(G.induce (Tᶜ : Set V)).ConnectedComponent`
(co wymaga Subtype), bedziemy charakteryzowac komponente bezposrednio jako
`(G.induce (↑T : Set V)ᶜ).connectedComponentMk ⟨a, ha⟩.supp` dla wybranego
swiadka `a ∉ T`.

Kluczowe definicje:
* `componentOf G T a ha` — komponenta wierzcholka $a \in V \setminus T$ w grafie
  indukowanym `G - T`.
* `componentSize G T a ha` — kardynalność tej komponenty (jako Finset V).
* `existsMinComponent` — minimalizacja po skonczonym zbiorze swiadkow. -/

section ComponentInfra

variable [Fintype V] [DecidableEq V]

/-- **Komponenta wierzcholka w grafie indukowanym** (po usunieciu zbioru `T`):
dla `a ∈ V \ T`, `componentOf G T a ha` to obraz w `Set V` komponenty
zawierajacej `a` w grafie `G.induce ((↑T)ᶜ : Set V)`. -/
noncomputable def componentOf (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (a : V) (ha : a ∉ T) : Set V :=
  ((G.induce ((↑T : Set V))ᶜ).connectedComponentMk
    ⟨a, by simp [ha]⟩).supp.image Subtype.val

/-- **Komponenta jako Finset V** (do liczenia kardynalności). -/
noncomputable def componentFinsetOf (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (a : V) (ha : a ∉ T) : Finset V := by
  classical
  exact (componentOf G T a ha).toFinset

/-- **Rozmiar komponenty zawierajacej `a` w `G - T`**. -/
noncomputable def componentSize (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (a : V) (ha : a ∉ T) : ℕ :=
  (componentFinsetOf G T a ha).card

/-- `a` nalezy do swojej komponenty. -/
theorem mem_componentOf (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (a : V) (ha : a ∉ T) :
    a ∈ componentOf G T a ha := by
  unfold componentOf
  simp only [Set.mem_image, SimpleGraph.ConnectedComponent.mem_supp_iff,
    Subtype.exists]
  refine ⟨a, by simp [ha], ?_, rfl⟩
  rfl

/-- Komponenta nie zawiera elementow `T`. -/
theorem componentOf_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (a : V) (ha : a ∉ T) :
    ∀ w ∈ componentOf G T a ha, w ∉ T := by
  intro w hw hwT
  unfold componentOf at hw
  simp only [Set.mem_image, Subtype.exists] at hw
  obtain ⟨w', hw', _, hweq⟩ := hw
  -- w' = ⟨w, hw'⟩ i hw' : w ∉ ↑T
  subst hweq
  simp only [Set.mem_compl_iff, Finset.mem_coe] at hw'
  exact hw' hwT

/-- Komponenta jest niepusta (zawiera `a`). -/
theorem componentOf_nonempty (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (a : V) (ha : a ∉ T) :
    (componentOf G T a ha).Nonempty :=
  ⟨a, mem_componentOf G T a ha⟩

/-- Rozmiar komponenty jest dodatni (bo zawiera `a`). -/
theorem componentSize_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (a : V) (ha : a ∉ T) :
    0 < componentSize G T a ha := by
  classical
  unfold componentSize componentFinsetOf
  rw [Finset.card_pos]
  have hne : (componentOf G T a ha).Nonempty := componentOf_nonempty G T a ha
  rw [Set.toFinset_nonempty]
  exact hne

/-- **Komponenta jest podzbiorem `V \ T`**. -/
theorem componentOf_subset_compl (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (a : V) (ha : a ∉ T) :
    componentOf G T a ha ⊆ ((↑T : Set V))ᶜ := by
  intro w hw
  simp only [Set.mem_compl_iff, Finset.mem_coe]
  exact componentOf_disjoint G T a ha w hw

end ComponentInfra

/-! ### Phase B.3b.2: charakteryzacja niespójności + minimalizacja swiadkow

Lematy:
* `componentOf_eq_iff_reachable` — rownosc komponent przez Reachable.
* `disconnected_split` — z `¬ Connected G[V\T]` (i `|V\T| ≥ 2`) wyciagamy dwa
  swiadki `a, b ∈ V\T` z roznymi komponentami (i `b ∉ componentOf a`).
* `componentOf_proper_subset_of_neq` — jesli komponenty sa rozne, to
  `componentOf a ⊊ V \ T`.
* `componentSize_lt_compl_card` — `componentSize < |V\T|` przy niespojnosci.
* `existsMinWitness` — wybor czworki `(x,y,z,a)` z minimalnym
  `componentSize G {x,y,z} a`. -/

section ComponentSplit

variable [Fintype V] [DecidableEq V]

/-- **Reachability w grafie indukowanym przez Set V**: jesli mamy `a, b ∈ V \ T`,
to `connectedComponentMk` ich rownosc to dokladnie reachability w `G - T`. -/
theorem componentOf_eq_iff_reachable (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) {a b : V} (ha : a ∉ T) (hb : b ∉ T) :
    componentOf G T a ha = componentOf G T b hb ↔
    (G.induce ((↑T : Set V))ᶜ).Reachable
      ⟨a, by simp [ha]⟩ ⟨b, by simp [hb]⟩ := by
  classical
  constructor
  · intro hEq
    -- componentOf a = componentOf b → b ∈ componentOf a → reachable.
    have hb_in_a : b ∈ componentOf G T a ha := by
      rw [hEq]; exact mem_componentOf G T b hb
    unfold componentOf at hb_in_a
    simp only [Set.mem_image, SimpleGraph.ConnectedComponent.mem_supp_iff,
      Subtype.exists] at hb_in_a
    obtain ⟨b', hb', hReach, hbeq⟩ := hb_in_a
    -- hReach : connectedComponentMk ⟨b', hb'⟩ = connectedComponentMk ⟨a, _⟩
    -- hbeq : b' = b
    subst hbeq
    have hReach' := SimpleGraph.ConnectedComponent.exact hReach
    exact hReach'.symm
  · intro hR
    -- Reachable ⟨a, _⟩ ⟨b, _⟩ → connectedComponentMk równe → componentOf równe.
    have heq : (G.induce ((↑T : Set V))ᶜ).connectedComponentMk ⟨a, by simp [ha]⟩ =
        (G.induce ((↑T : Set V))ᶜ).connectedComponentMk ⟨b, by simp [hb]⟩ :=
      SimpleGraph.ConnectedComponent.sound hR
    unfold componentOf
    rw [heq]

/-- **Symetria komponent**: jesli `b ∈ componentOf G T a ha`, to
`componentOf G T b hb = componentOf G T a ha`. -/
theorem componentOf_eq_of_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) {a b : V} (ha : a ∉ T) (hb : b ∉ T)
    (hba : b ∈ componentOf G T a ha) :
    componentOf G T b hb = componentOf G T a ha := by
  classical
  rw [componentOf_eq_iff_reachable]
  -- b ∈ componentOf G T a ha → reachable.
  unfold componentOf at hba
  simp only [Set.mem_image, SimpleGraph.ConnectedComponent.mem_supp_iff,
    Subtype.exists] at hba
  obtain ⟨b', hb', hReach, hbeq⟩ := hba
  subst hbeq
  exact SimpleGraph.ConnectedComponent.exact hReach

/-- **Disconnected → 2 swiadki w roznych komponentach**: jesli `(G - T)` nie jest
spojny (a `V \ T` ma co najmniej 2 elementy), to istnieja `a, b ∈ V \ T` takie ze
`b ∉ componentOf G T a ha` (czyli komponenty sa rozne). -/
theorem disconnected_split (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (hcompl : 2 ≤ (Finset.univ \ T).card)
    (hSep : ¬ (G.induce ((↑T : Set V))ᶜ).Connected) :
    ∃ a : V, ∃ ha : a ∉ T, ∃ b : V, ∃ hb : b ∉ T,
      b ∉ componentOf G T a ha := by
  classical
  -- |Finset.univ \ T| ≥ 2 ⇒ V \ T jest niepusty.
  have hne_compl : (Finset.univ \ T).Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨a, ha_in⟩ := hne_compl
  rw [Finset.mem_sdiff] at ha_in
  obtain ⟨_, ha⟩ := ha_in
  refine ⟨a, ha, ?_⟩
  -- Pokazujemy: istnieje b ∉ T z b ∉ componentOf G T a ha.
  -- Z niespojnosci G[V\T]: nie wszystkie wierzcholki sa osiagalne z a.
  -- Najpierw sprawdzamy czy V \ T jest nontrivial (Nonempty z hcompl).
  haveI : Nonempty (((↑T : Set V))ᶜ : Set V) := by
    refine ⟨⟨a, ?_⟩⟩; simp [ha]
  -- Z hSep: ¬ Connected. Ponieważ V\T jest niepuste (Nonempty), to ¬ Preconnected.
  have hNotPre : ¬ (G.induce ((↑T : Set V))ᶜ).Preconnected := by
    intro hPre
    apply hSep
    exact ⟨hPre⟩
  -- Z ¬ Preconnected: ∃ u v, ¬ Reachable u v.
  unfold SimpleGraph.Preconnected at hNotPre
  push_neg at hNotPre
  obtain ⟨u, v, huv⟩ := hNotPre
  -- Albo a osiagalne z u, albo nie.
  -- Konstrukcja: a → u → v lancuch nie istnieje.
  -- Wiec ∃ z roznicy ¬ Reachable a z (dla z = u albo z = v).
  -- Formalnie: jesli Reachable a u, to ¬ Reachable a v (bo Reachable u v fałsz).
  -- W przeciwnym razie ¬ Reachable a u.
  by_cases hau : (G.induce ((↑T : Set V))ᶜ).Reachable ⟨a, by simp [ha]⟩ u
  · -- Reachable a u, więc ¬ Reachable a v (gdyby Reachable a v, to Reachable u v).
    have hav : ¬ (G.induce ((↑T : Set V))ᶜ).Reachable ⟨a, by simp [ha]⟩ v := by
      intro hav
      exact huv (hau.symm.trans hav)
    -- v.val ∉ T (bo v : (↑T)ᶜ).
    have hv_not : v.val ∉ T := by
      have hp := v.property
      simp only [Set.mem_compl_iff, Finset.mem_coe] at hp
      exact hp
    refine ⟨v.val, hv_not, ?_⟩
    -- Pokazujemy: v.val ∉ componentOf G T a ha.
    intro hmem
    apply hav
    -- componentOf a = componentOf v ↔ Reachable.
    have hReach := (componentOf_eq_iff_reachable G T ha hv_not).mp
      (componentOf_eq_of_mem G T ha hv_not hmem).symm
    -- hReach : Reachable ⟨a,_⟩ ⟨v.val, _⟩
    -- Trzeba: Reachable ⟨a,_⟩ v
    have : (⟨v.val, by simp [hv_not]⟩ : (((↑T : Set V))ᶜ : Set V)) = v := by
      apply Subtype.ext; rfl
    rw [this] at hReach
    exact hReach
  · -- ¬ Reachable a u.
    have hu_not : u.val ∉ T := by
      have hp := u.property
      simp only [Set.mem_compl_iff, Finset.mem_coe] at hp
      exact hp
    refine ⟨u.val, hu_not, ?_⟩
    intro hmem
    apply hau
    have hReach := (componentOf_eq_iff_reachable G T ha hu_not).mp
      (componentOf_eq_of_mem G T ha hu_not hmem).symm
    have : (⟨u.val, by simp [hu_not]⟩ : (((↑T : Set V))ᶜ : Set V)) = u := by
      apply Subtype.ext; rfl
    rw [this] at hReach
    exact hReach

/-- **Komponenta jest wlasciwym podzbiorem $V \setminus T$** przy niespojnosci:
jesli `b ∉ componentOf G T a ha` (gdzie `b ∈ V \ T`), to
`componentOf G T a ha ⊆ V \ T \ {b}`, a wiec `|componentOf| ≤ |V \ T| - 1`. -/
theorem componentSize_lt_compl_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) {a : V} (ha : a ∉ T) {b : V} (hb : b ∉ T)
    (hbnotin : b ∉ componentOf G T a ha) :
    componentSize G T a ha ≤ (Finset.univ \ T).card - 1 := by
  classical
  unfold componentSize componentFinsetOf
  -- (componentOf G T a ha).toFinset ⊆ (Finset.univ \ T).erase b.
  have hsub : (componentOf G T a ha).toFinset ⊆ (Finset.univ \ T).erase b := by
    intro w hw
    rw [Set.mem_toFinset] at hw
    rw [Finset.mem_erase, Finset.mem_sdiff]
    refine ⟨?_, Finset.mem_univ _, componentOf_disjoint G T a ha w hw⟩
    intro hwb; subst hwb; exact hbnotin hw
  have hcard_le : ((componentOf G T a ha).toFinset).card ≤
      ((Finset.univ \ T).erase b).card :=
    Finset.card_le_card hsub
  -- ((Finset.univ \ T).erase b).card = (Finset.univ \ T).card - 1.
  have hb_in : b ∈ Finset.univ \ T := by
    rw [Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, hb⟩
  rw [Finset.card_erase_of_mem hb_in] at hcard_le
  exact hcard_le

end ComponentSplit

/-! ### Phase B.3b.3: glowny argument Diestel 3.2.1

Glowne twierdzenie: kazdy 3-spojny graf $G \ne K^4$ zawiera krawedz $uv$ taka ze
$G/uv$ jest rowniez 3-spojny.

Strategia (Diestel str. 45-46):
1. By_contra: dla kazdej krawedzi $xy \in E(G)$, $G/xy$ NIE jest 3-spojny.
2. Z `not_isKConnected_three_extract` + `exists_witness_separator`: dla kazdej
   krawedzi $xy$ istnieje swiadek $z$ taki ze $\{x,y,z\}$ separuje $G$.
3. Spośród trojek-swiadkow $(x,y,z)$ z dodatkowym wyborem komponenty (tj. czworek
   $(x,y,z,a)$), wybieramy minimalny rozmiar komponenty `componentSize`.
4. Niech `(x,y,z,a)` to wybor minimalny i `C = componentOf G {x,y,z} a`. Z 3-spojnosci
   (`exists_neighbor_outside_separator`) wierzcholek $z$ ma sąsiada $v$ poza $\{x,y,z\}$.
5. Pokazujemy ze $v \in C$ (przez analize sąsiadow $z$ w $G - \{x,y,z\}$).
6. Rozpatrujemy kontrakcje $G/zv$: tez nie 3-spojna, daje swiadka $w$ z $\{z,v,w\}$
   separatorem $G$.
7. Dla `D = componentOf G {z,v,w} x` (komponenta zawierajaca $x$ — istnieje bo $x ~_G y$
   i $\{x,y\} \cap \{z,v,w\}$ ma malo elementow): $|D \cap C| < |C|$, sprzecznosc
   z minimalnoscia.

Phase B.3b.3 implementuje krok 1-3 (wybor minimalny). Kroki 4-7 sa rozpisane w
sekcji `MainArgument`. -/

section MinWitness

variable [Fintype V] [DecidableEq V]

/-- **Predykat ważnej czworki**: `(x, y, z, a)` jest wazna jesli:
* $x \sim_G y$ (krawedz),
* $z \notin \{x, y\}$ (swiadek separatora rozny od krawedzi),
* $\{x,y,z\}$ jest separatorem $G$,
* $a \notin \{x,y,z\}$ (swiadek komponenty). -/
def IsValidWitness (G : SimpleGraph V) [DecidableRel G.Adj] (q : V × V × V × V) : Prop :=
  G.Adj q.1 q.2.1 ∧ q.2.2.1 ∉ ({q.1, q.2.1} : Finset V) ∧
  q.2.2.2 ∉ ({q.1, q.2.1, q.2.2.1} : Finset V) ∧
  ¬ (G.induce ((↑({q.1, q.2.1, q.2.2.1} : Finset V) : Set V))ᶜ).Connected

/-- **Funkcja kosztu**: `componentSize` na ważnej czworce, `|V| + 1` na nieprawidlowej.
Klasyczna konstrukcja (uzywa `Classical.dec`). -/
noncomputable def witnessCost (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : V × V × V × V) : ℕ := by
  classical
  exact if h : IsValidWitness G q then
    componentSize G ({q.1, q.2.1, q.2.2.1} : Finset V) q.2.2.2 h.2.2.1
  else
    Fintype.card V + 1

/-- Jesli `q` jest wazna, to `witnessCost G q = componentSize ...`. -/
theorem witnessCost_of_valid (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : V × V × V × V) (h : IsValidWitness G q) :
    witnessCost G q =
      componentSize G ({q.1, q.2.1, q.2.2.1} : Finset V) q.2.2.2 h.2.2.1 := by
  classical
  unfold witnessCost
  rw [dif_pos h]

/-- Jesli `q` nie jest wazna, to `witnessCost G q = |V| + 1`. -/
theorem witnessCost_of_invalid (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : V × V × V × V) (h : ¬ IsValidWitness G q) :
    witnessCost G q = Fintype.card V + 1 := by
  classical
  unfold witnessCost
  rw [dif_neg h]

/-- **Istnienie minimalnej czworki**: jesli istnieje co najmniej jedna ważna czworka
$q$, to istnieje minimalizator `qmin` po `Finset.univ`. Przy tym `witnessCost qmin < |V| + 1`,
wiec `qmin` jest wazna. -/
theorem exists_min_validWitness (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] (hex : ∃ q : V × V × V × V, IsValidWitness G q) :
    ∃ q : V × V × V × V, IsValidWitness G q ∧
      ∀ q' : V × V × V × V, IsValidWitness G q' → witnessCost G q ≤ witnessCost G q' := by
  classical
  -- Finset.univ jest niepusty (Nonempty V).
  have hUniv_ne : (Finset.univ : Finset (V × V × V × V)).Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨(v, v, v, v), Finset.mem_univ _⟩
  obtain ⟨qmin, _, hmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (V × V × V × V)) (witnessCost G) hUniv_ne
  -- hmin : ∀ q' ∈ Finset.univ, witnessCost G qmin ≤ witnessCost G q'
  -- Pokazujemy: qmin jest wazna.
  -- Najpierw witnessCost qmin ≤ witnessCost q0 dla wybranego q0 ważnego.
  obtain ⟨q0, hq0_valid⟩ := hex
  have hqmin_le : witnessCost G qmin ≤ witnessCost G q0 := hmin q0 (Finset.mem_univ _)
  rw [witnessCost_of_valid G q0 hq0_valid] at hqmin_le
  -- componentSize q0 ≤ |V|: z componentFinsetOf ⊆ Finset.univ.
  have hSize_le : componentSize G ({q0.1, q0.2.1, q0.2.2.1} : Finset V) q0.2.2.2 hq0_valid.2.2.1
      ≤ Fintype.card V := by
    unfold componentSize componentFinsetOf
    calc ((componentOf G _ _ _).toFinset).card
        ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card V := Finset.card_univ
  have hqmin_lt : witnessCost G qmin < Fintype.card V + 1 := by omega
  -- qmin jest wazna (bo jesli nie, to witnessCost qmin = |V| + 1).
  have hqmin_valid : IsValidWitness G qmin := by
    by_contra hnv
    rw [witnessCost_of_invalid G qmin hnv] at hqmin_lt
    omega
  refine ⟨qmin, hqmin_valid, ?_⟩
  intro q' hq'_valid
  exact hmin q' (Finset.mem_univ _)

end MinWitness

/-! ### Phase B.3b.3b: cegly do finalnej sprzecznosci

Pierwsza cegla: lemat o krawedzi wewnatrz komponenty. -/

section ComponentAdj

variable [Fintype V] [DecidableEq V]

/-- **Krawedz w `G - T` daje rownosc komponent**: jesli `a, b ∉ T` i `G.Adj a b`,
to `componentOf G T a ha = componentOf G T b hb`. -/
theorem componentOf_eq_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) {a b : V} (ha : a ∉ T) (hb : b ∉ T)
    (hadj : G.Adj a b) :
    componentOf G T a ha = componentOf G T b hb := by
  classical
  rw [componentOf_eq_iff_reachable]
  -- Reachable ⟨a, _⟩ ⟨b, _⟩ w G.induce ((↑T)ᶜ).
  -- a~b w G, a, b ∈ (↑T)ᶜ, wiec krawedz w grafie indukowanym.
  apply SimpleGraph.Adj.reachable
  exact hadj

/-- **Sasiad w `V \ T` lezy w tej samej komponencie**: dla `a ∉ T`, jesli
`G.Adj a b` i `b ∉ T`, to `b ∈ componentOf G T a ha`. -/
theorem mem_componentOf_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) {a b : V} (ha : a ∉ T) (hb : b ∉ T)
    (hadj : G.Adj a b) :
    b ∈ componentOf G T a ha := by
  classical
  have heq := componentOf_eq_of_adj G T hb ha hadj.symm
  rw [← heq]
  exact mem_componentOf G T b hb

end ComponentAdj

/-! ### Phase B.3b.3c (Cegla 1): Sasiad separatora w komponencie

Dla minimalnej czworki `(x*, y*, z*, a*)` z separatorem `T* = {x*, y*, z*}`
i komponenta `C* = componentOf G T* a*`, pokazujemy ze `z*` ma sasiada w `C*`.

Strategia: G - {x*, y*} (2 wierzcholki, |S| = 2 < 3) jest spojne z 3-spojnosci.
Bierzemy sciezke od `a*` do `z*` w G - {x*, y*}. Ta sciezka startuje w `C*` (bo
`a* ∈ C*`) i konczy poza `C*` (bo `z* ∈ T*`, a `C* ⊆ V \ T*`). Wiec gdzies na
sciezce mamy krawedz wychodzaca z `C*`. Pierwsza taka krawedz `(u, w)` ma `u ∈ C*`,
`w ∉ C*`, `w ∈ V \ {x*, y*}`. Dwa przypadki:
* `w ∉ T*`: wtedy `w ∈ V \ T*`, `u ~ w` w `G - T*`, wiec `w ∈ componentOf u = C*`.
  Sprzecznosc.
* `w ∈ T*`: skoro `w ∈ V \ {x*, y*}`, jedyna mozliwosc to `w = z*`. Czyli
  `u ∈ C*` jest sasiadem `z*`. Done. -/

section NeighborInComponent

variable [Fintype V] [DecidableEq V]

/-- **Pomocniczy lemat: pierwsza krawedz wychodzaca z C wzdluz spaceru**:
dla spaceru `p` w grafie indukowanym `G - {x, y}` (gdzie `x ≠ y`) od `a'` do `b'`,
jesli `a' ∈ C` (gdzie `C : Set V`) i `b' ∉ C`, to istnieje krawedz `(u, w)` w `G`
(z `u ∈ C`, `w ∈ V \ {x, y}`, `w ∉ C`).

Dowod przez indukcje po Walk. -/
theorem exists_exit_edge_along_walk
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V)
    (C : Set V) :
    ∀ {a' b' : (((↑({x, y} : Finset V) : Set V))ᶜ : Set V)}
      (_p : (G.induce (((↑({x, y} : Finset V) : Set V))ᶜ : Set V)).Walk a' b')
      (_ha'C : (a' : V) ∈ C) (_hb'C : (b' : V) ∉ C),
      ∃ u w : V, G.Adj u w ∧ u ∈ C ∧ w ∉ C ∧
        w ∉ ({x, y} : Finset V) := by
  intro a' b' p
  induction p with
  | nil =>
    intro ha'C hb'C
    exact (hb'C ha'C).elim
  | @cons a'' c'' b'' hadj p' ih =>
    intro ha''C hb''C
    -- a'' ~ c'' w G.induce. Bierzemy adj w G.
    have hadjG : G.Adj a''.val c''.val := by
      rw [induce_adj] at hadj; exact hadj
    -- c'' ∈ V \ {x, y} z definicji subtype.
    have hc''_not_xy : c''.val ∉ ({x, y} : Finset V) := by
      have hp := c''.property
      simp only [Set.mem_compl_iff, Finset.mem_coe] at hp
      exact hp
    by_cases hcC : (c'' : V) ∈ C
    · -- c'' ∈ C, indukcyjnie po p'.
      exact ih hcC hb''C
    · -- c'' ∉ C: pierwsza krawedz wychodzi z C.
      exact ⟨a''.val, c''.val, hadjG, ha''C, hcC, hc''_not_xy⟩

/-- **Cegla 1**: dla 3-spojnego grafu G, jesli T = {x, y, z} jest separatorem
(z `x ≠ y`, `z ∉ {x, y}`) i `a ∉ T`, to `z` ma sasiada w komponencie
`componentOf G T a ha`.

Uwaga: lemat jest asymetryczny - wymaga `z` *spoza* edge'a `xy` (czyli z to "trzeci"
element separatora). Dla minimalnej czworki `(x*, y*, z*, a*)` zastosujemy to do `z*`.

Dowod: G - {x, y} jest spojne (z 3-spojnosci, bo |{x,y}| = 2 < 3). Bierzemy walk
od a do z w G - {x, y}. Walk startuje w C (bo a ∈ C), konczy poza C (bo z ∈ T).
Wiec po drodze jest krawedz wychodzaca z C: `(u, w)` z `u ∈ C, w ∉ C, w ∈ V \ {x, y}`.
Jesli `w ∉ T`, to `w ∈ V \ T`, `u ~ w` w G - T, wiec `w ∈ componentOf u = C` -
sprzecznosc. Wiec `w ∈ T`. Skoro `w ∈ V \ {x, y}` i `w ∈ T = {x,y,z}`, to `w = z`.
Czyli `u ∈ C` jest sasiadem `z`. -/
theorem each_separator_vertex_has_neighbor_in_C
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.IsKConnected 3)
    {x y z a : V} (hxy : x ≠ y) (hzxy : z ∉ ({x, y} : Finset V))
    (ha : a ∉ ({x, y, z} : Finset V))
    (hSep : ¬ (G.induce ((↑({x, y, z} : Finset V) : Set V))ᶜ).Connected) :
    ∃ v : V, v ∈ componentOf G ({x, y, z} : Finset V) a ha ∧ G.Adj z v := by
  classical
  haveI : Nontrivial V := ⟨x, y, hxy⟩
  -- z ∈ T (jako rfl), z ≠ x, z ≠ y.
  have hzT : z ∈ ({x, y, z} : Finset V) := by simp
  have hzx : z ≠ x := by
    intro hzx; subst hzx; exact hzxy (by simp)
  have hzy : z ≠ y := by
    intro hzy; subst hzy; exact hzxy (by simp)
  -- C = componentOf G T a.
  set T : Finset V := ({x, y, z} : Finset V) with hT_def
  set C : Set V := componentOf G T a ha with hC_def
  -- a ∈ C (z definicji).
  have haC : a ∈ C := mem_componentOf G T a ha
  -- z ∉ C (z componentOf_disjoint).
  have hzNotC : z ∉ C := by
    intro hzC; exact componentOf_disjoint G T a ha z hzC hzT
  -- G - {x, y} jest spojne (z 3-spojnosci).
  have hvc : G.IsVertexConnected 3 := h3.isVertexConnected
  have hxy_card : ({x, y} : Finset V).card < 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
    omega
  have hConn := hvc.2 ({x, y} : Finset V) hxy_card
  -- Konwertuj do (↑{x,y})ᶜ.
  have hConn' : (G.induce ((↑({x, y} : Finset V) : Set V))ᶜ).Connected := by
    rw [set_compl_finset_eq_univ_sdiff]; exact hConn
  -- a, z ∈ V \ {x, y}.
  have ha_xy : a ∉ ({x, y} : Finset V) := by
    intro h
    rw [Finset.mem_insert, Finset.mem_singleton] at h
    apply ha
    rcases h with rfl | rfl
    · rw [hT_def]; simp
    · rw [hT_def]; simp
  have hz_xy : z ∉ ({x, y} : Finset V) := hzxy
  -- Reachable ⟨a, _⟩ ⟨z, _⟩ w G - {x, y}.
  have ha_set : a ∈ ((↑({x, y} : Finset V) : Set V))ᶜ := by
    simp only [Set.mem_compl_iff, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at ha_xy
    exact ha_xy
  have hz_set : z ∈ ((↑({x, y} : Finset V) : Set V))ᶜ := by
    simp only [Set.mem_compl_iff, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hzx, hzy⟩
  have hReach := hConn'.preconnected ⟨a, ha_set⟩ ⟨z, hz_set⟩
  obtain ⟨p⟩ := hReach
  -- Z exists_exit_edge_along_walk: pierwsza krawedz z C.
  obtain ⟨u, w, hadj, huC, hwNotC, hw_not_xy⟩ :=
    exists_exit_edge_along_walk G x y C p haC hzNotC
  -- Analiza w: czy w ∈ T?
  by_cases hwT : w ∈ T
  · -- w ∈ T = {x, y, z}, w ∉ {x, y}, wiec w = z.
    have hwz : w = z := by
      simp [hT_def, Finset.mem_insert, Finset.mem_singleton] at hwT
      rcases hwT with rfl | rfl | h
      · exact (hw_not_xy (by simp)).elim
      · exact (hw_not_xy (by simp)).elim
      · exact h
    subst hwz
    refine ⟨u, huC, hadj.symm⟩
  · -- w ∉ T: wtedy u ~ w w G - T, wiec w ∈ componentOf u.
    -- u ∈ C, wiec u ∉ T (z componentOf_disjoint).
    have huNotT : u ∉ T := componentOf_disjoint G T a ha u huC
    -- componentOf G T u huNotT = componentOf G T a ha = C (z componentOf_eq_of_mem).
    have hCuEq : componentOf G T u huNotT = C := by
      rw [hC_def]
      exact componentOf_eq_of_mem G T ha huNotT huC
    -- w ∈ componentOf G T u (z mem_componentOf_of_adj).
    have hwInCu : w ∈ componentOf G T u huNotT :=
      mem_componentOf_of_adj G T huNotT hwT hadj
    rw [hCuEq] at hwInCu
    exact (hwNotC hwInCu).elim

end NeighborInComponent

/-! ### Phase B.3b.3c (Cegla 2a): inkluzja komponent przy rozlacznosci T1

Dla minimalnej czworki `(x*, y*, z*, a*)` z `T* = {x*, y*, z*}`,
`C* = componentOf G T* a*`, oraz drugiej trojki `T2 = {z*, v, w}` (separatora
G po kontrakcji `zv`), Diestel str. 46 podaje argument:

Rozwazmy komponente `D = componentOf G T2 d` (w grafie `G - T2`) dla `d` z `D`.
Jesli `D ∩ T* = ∅` (t.j. komponenta `D` nie zawiera zadnego elementu pierwszego
separatora), to caly walk `d → c` w `G - T2` (dla `c ∈ D`) lezy w `D`, wiec
unikajac `T*`. Stad `c` jest osiagalne z `d` w `G - T*`. Jesli dodatkowo
`d ∈ C*`, to `c ∈ C*`. Czyli `D ⊆ C*`.

To jest **klucz do Cegly 2** Diestel 3.2.1: argument bezposrednio bez podzialu
na podprzypadki Subcase A.1/A.2. Strukturalna wlasnosc `D ∩ T* = ∅` bedzie
spelniona dla wlasciwie wybranej komponenty `D` w finalnym dowodzie. -/

section ComponentSubset

variable [Fintype V] [DecidableEq V]

/-- **Pomocniczy lemat: vertex in componentOf via Reachable**: dla `b, c ∉ T`,
`c ∈ componentOf G T b hb` wtedy i tylko wtedy gdy istnieje walk `b → c`
w `G.induce (↑T)ᶜ`. -/
theorem mem_componentOf_iff_reachable
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) {b c : V} (hb : b ∉ T) (hc : c ∉ T) :
    c ∈ componentOf G T b hb ↔
    (G.induce ((↑T : Set V))ᶜ).Reachable
      ⟨b, by simp [hb]⟩ ⟨c, by simp [hc]⟩ := by
  classical
  constructor
  · intro hmem
    -- componentOf G T b hb = componentOf G T c hc (z componentOf_eq_of_mem zastosowanego do c).
    -- Stad Reachable b c.
    have hcb := componentOf_eq_of_mem G T hb hc hmem
    -- hcb : componentOf G T c hc = componentOf G T b hb
    -- chcemy : Reachable ⟨b, _⟩ ⟨c, _⟩
    rw [componentOf_eq_iff_reachable] at hcb
    exact hcb.symm
  · intro hR
    -- Reachable b c → componentOf b = componentOf c → c ∈ componentOf c = componentOf b.
    have hEq : componentOf G T b hb = componentOf G T c hc :=
      (componentOf_eq_iff_reachable G T hb hc).mpr hR
    rw [hEq]
    exact mem_componentOf G T c hc

/-- **Cegla 2a (Phase B.3b.3c) Diestel 3.2.1**: dla dwoch zbiorow `T1, T2 : Finset V`
i wierzcholka `d ∉ T2` z komponenta `D = componentOf G T2 d`, jesli:
* `D ∩ T1 = ∅` (komponenta D unika T1),
* `d ∈ componentOf G T1 a` (D i C dziela wierzcholek d),
to `D ⊆ componentOf G T1 a`.

Argument (Diestel str. 46): walk od `d` do dowolnego `c ∈ D` w `G - T2` ma caly
support w `D` (bo `D` jest komponenta). Skoro `D ∩ T1 = ∅`, walk unika `T1`,
wiec lezy w `G - T1`. Stad `c` osiagalne z `d` w `G - T1`, czyli `c` w
komponencie `d` w `G - T1` = `componentOf a` (bo `d ∈ componentOf a`). -/
theorem componentOf_subset_componentOf_of_disjoint_T1
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (T1 T2 : Finset V) {a d : V}
    (ha : a ∉ T1) (hd2 : d ∉ T2)
    (hD_disj_T1 : ∀ x ∈ componentOf G T2 d hd2, x ∉ T1)
    (hd_in_C : d ∈ componentOf G T1 a ha) :
    componentOf G T2 d hd2 ⊆ componentOf G T1 a ha := by
  classical
  -- d ∉ T1 (z hD_disj_T1 + d ∈ componentOf G T2 d).
  have hd1 : d ∉ T1 := hD_disj_T1 d (mem_componentOf G T2 d hd2)
  -- componentOf G T1 d = componentOf G T1 a (bo d ∈ C).
  have hCd_eq : componentOf G T1 d hd1 = componentOf G T1 a ha :=
    componentOf_eq_of_mem G T1 ha hd1 hd_in_C
  intro c hc
  -- c ∈ D = componentOf G T2 d
  -- Cel: c ∈ componentOf G T1 a = componentOf G T1 d.
  rw [← hCd_eq]
  -- c ∉ T1 (z hD_disj_T1 zastosowanego do c).
  have hc1 : c ∉ T1 := hD_disj_T1 c hc
  -- c ∉ T2 (z componentOf_disjoint).
  have hc2 : c ∉ T2 := componentOf_disjoint G T2 d hd2 c hc
  -- d ∈ (↑T2)ᶜ jako Set V.
  have hd_set2 : d ∈ ((↑T2 : Set V))ᶜ := by
    simp only [Set.mem_compl_iff, Finset.mem_coe]; exact hd2
  -- c ∈ (↑T2)ᶜ jako Set V.
  have hc_set2 : c ∈ ((↑T2 : Set V))ᶜ := by
    simp only [Set.mem_compl_iff, Finset.mem_coe]; exact hc2
  -- Z mem_componentOf_iff_reachable: ∃ walk d → c w G.induce (↑T2)ᶜ.
  have hReach2 : (G.induce ((↑T2 : Set V))ᶜ).Reachable
      ⟨d, hd_set2⟩ ⟨c, hc_set2⟩ :=
    (mem_componentOf_iff_reachable G T2 hd2 hc2).mp hc
  -- d ∈ (↑T1)ᶜ, c ∈ (↑T1)ᶜ.
  have hd_set1 : d ∈ ((↑T1 : Set V))ᶜ := by
    simp only [Set.mem_compl_iff, Finset.mem_coe]; exact hd1
  have hc_set1 : c ∈ ((↑T1 : Set V))ᶜ := by
    simp only [Set.mem_compl_iff, Finset.mem_coe]; exact hc1
  -- Cel: c ∈ componentOf G T1 d hd1.
  -- Wystarczy pokazac Reachable ⟨d, _⟩ ⟨c, _⟩ w G.induce (↑T1)ᶜ.
  suffices hReach1 : (G.induce ((↑T1 : Set V))ᶜ).Reachable
      ⟨d, hd_set1⟩ ⟨c, hc_set1⟩ from
    (mem_componentOf_iff_reachable G T1 hd1 hc1).mpr hReach1
  -- Wyciagamy walk Q' w G.induce (↑T2)ᶜ.
  refine hReach2.elim (fun Q' => ?_)
  -- Q' : (G.induce (↑T2)ᶜ).Walk ⟨d, _⟩ ⟨c, _⟩
  -- Mapujemy Q' do walka Q w G przez Embedding.induce.
  set Q : G.Walk d c := Q'.map (Embedding.induce ((↑T2 : Set V))ᶜ).toHom
  -- Pokazujemy: ∀ x ∈ Q.support, x ∈ ((↑T1 : Set V))ᶜ.
  -- Najpierw: ∀ x ∈ Q.support, x ∈ componentOf G T2 d hd2
  -- (bo cale Q' lezy w komponencie d w G - T2).
  have hQ_supp : ∀ x ∈ Q.support, x ∈ componentOf G T2 d hd2 := by
    intro x hx
    -- Q.support = List.map Subtype.val Q'.support (z Walk.support_map).
    have hsupp_eq : Q.support = List.map Subtype.val Q'.support := by
      have := SimpleGraph.Walk.support_map
        (Embedding.induce ((↑T2 : Set V))ᶜ).toHom Q'
      simpa using this
    rw [hsupp_eq] at hx
    rw [List.mem_map] at hx
    obtain ⟨⟨x', hx'⟩, hx'_in, hx'_eq⟩ := hx
    -- hx' : x' ∈ ((↑T2)ᶜ : Set V), hx'_eq : x' = x
    subst hx'_eq
    -- Cel: x' ∈ componentOf G T2 d hd2.
    -- x' jest na walku Q' z d do c, wiec x' ∈ componentOf G T2 d.
    -- Konkretnie: takeUntil ⟨x', hx'⟩ daje subwalk d → ⟨x', hx'⟩, czyli Reachable.
    have hx'_notT2 : x' ∉ T2 := by
      simp only [Set.mem_compl_iff, Finset.mem_coe] at hx'
      exact hx'
    -- Cel: x' ∈ componentOf G T2 d hd2.
    -- Reachable ⟨d, _⟩ ⟨x', _⟩ w G.induce (↑T2)ᶜ via takeUntil.
    have hReachDx : (G.induce ((↑T2 : Set V))ᶜ).Reachable
        ⟨d, hd_set2⟩ ⟨x', hx'⟩ :=
      ⟨Q'.takeUntil ⟨x', hx'⟩ hx'_in⟩
    exact (mem_componentOf_iff_reachable G T2 hd2 hx'_notT2).mpr hReachDx
  -- Stad ∀ x ∈ Q.support, x ∉ T1.
  have hQ_avoidT1 : ∀ x ∈ Q.support, x ∈ ((↑T1 : Set V))ᶜ := by
    intro x hx
    simp only [Set.mem_compl_iff, Finset.mem_coe]
    exact hD_disj_T1 x (hQ_supp x hx)
  -- Z Walk.induce: dostajemy walk w G.induce (↑T1)ᶜ.
  refine ⟨SimpleGraph.Walk.induce _ Q hQ_avoidT1⟩

/-- **Wniosek**: jesli w dodatkowo `componentOf G T1 a` zawiera wierzcholek `v ∈ T2`
(t.j. `v` jest w komponencie pierwszej, ale nie w komponencie drugiej),
to `componentSize G T2 d < componentSize G T1 a`.

Strukturalnie: `D = componentOf T2 d ⊆ C = componentOf T1 a` (Cegla 2a).
`v ∈ C \ D` (bo `v ∈ T2` ⇒ `v ∉ D` z disjoint). Stad `D ⊊ C`. -/
theorem componentSize_lt_of_disjoint_T1_and_witness
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (T1 T2 : Finset V) {a d : V}
    (ha : a ∉ T1) (hd2 : d ∉ T2)
    (hD_disj_T1 : ∀ x ∈ componentOf G T2 d hd2, x ∉ T1)
    (hd_in_C : d ∈ componentOf G T1 a ha)
    {v : V} (hv_in_C : v ∈ componentOf G T1 a ha) (hv_T2 : v ∈ T2) :
    componentSize G T2 d hd2 < componentSize G T1 a ha := by
  classical
  -- D ⊆ C (Cegla 2a).
  have hsub : componentOf G T2 d hd2 ⊆ componentOf G T1 a ha :=
    componentOf_subset_componentOf_of_disjoint_T1 G T1 T2 ha hd2 hD_disj_T1 hd_in_C
  -- v ∉ D (bo v ∈ T2, a D ⊆ V \ T2).
  have hv_notD : v ∉ componentOf G T2 d hd2 := by
    intro hvD
    exact componentOf_disjoint G T2 d hd2 v hvD hv_T2
  -- componentFinsetOf G T2 d ⊆ componentFinsetOf G T1 a, scisle (bo v ∈ C \ D).
  -- Pokazujemy: (componentOf T2 d).toFinset ⊂ (componentOf T1 a).toFinset.
  have hsub_fin : (componentOf G T2 d hd2).toFinset ⊆
      (componentOf G T1 a ha).toFinset := by
    intro x hx
    rw [Set.mem_toFinset] at hx ⊢
    exact hsub hx
  -- v ∈ (componentOf T1 a).toFinset, v ∉ (componentOf T2 d).toFinset.
  have hv_in_finC : v ∈ (componentOf G T1 a ha).toFinset := by
    rw [Set.mem_toFinset]; exact hv_in_C
  have hv_notin_finD : v ∉ (componentOf G T2 d hd2).toFinset := by
    rw [Set.mem_toFinset]; exact hv_notD
  -- Strict inclusion → strict cardinality.
  have hssub : (componentOf G T2 d hd2).toFinset ⊂
      (componentOf G T1 a ha).toFinset :=
    (Finset.ssubset_iff_of_subset hsub_fin).mpr ⟨v, hv_in_finC, hv_notin_finD⟩
  -- componentSize def odpowiada (componentOf ...).toFinset.card.
  change (componentFinsetOf G T2 d hd2).card < (componentFinsetOf G T1 a ha).card
  unfold componentFinsetOf
  exact Finset.card_lt_card hssub

end ComponentSubset

/-! ### Phase B.3b.3d (Cegla 3): glowne twierdzenie Diestel 3.2.1

`IsKConnected.three_exists_contractible_edge`: kazdy 3-spojny graf $G \ne K^4$
zawiera krawedz $uv$ taka ze $G/uv$ jest rowniez 3-spojny.

Strategia (Diestel str. 45-46):

1. By_contra: dla kazdej krawedzi $xy$, $G/xy$ NIE jest 3-spojny.
2. Wybieramy jakas krawedz w $G$ (wynika z $\delta \ge 3 > 0$).
3. Konstruujemy poczatkowa wazna czworke `(x, y, z, a)` z separatorem
   $T = \{x, y, z\}$ i swiadkiem `a` w komponencie.
4. Z `exists_min_validWitness` mamy minimalna czworke `(x*, y*, z*, a*)`,
   $T_1 = \{x^*, y^*, z^*\}$, $C^* = \mathrm{componentOf}\,G\,T_1\,a^*$.
5. Z Cegly 1 (`each_separator_vertex_has_neighbor_in_C`): istnieje
   $v \in C^*$ z $G.\mathrm{Adj}\,z^*\,v$.
6. By_contra dla krawedzi $z^* v$: $G/(z^* v)$ NIE 3-spojny → istnieje
   $w \ne z^*, v$ z $T_2 = \{z^*, v, w\}$ separatorem.
7. Wybieramy `s ∈ {x*, y*}` takie ze `s ∉ T_2` (zawsze istnieje, bo $|T_2| = 3$,
   a $\{x^*, y^*\}$ ma 2 elementy, wiec co najwyzej jeden moze byc w $T_2$).
8. Pozostaly element $\{x^*, y^*\}$ jest albo w $T_2$ (i wtedy automatycznie poza
   kazdym komponentem $G - T_2$), albo polaczony z $s$ przez krawedz $x^* y^*$
   w $G - T_2$ (czyli w tej samej komponencie co $s$).
9. Z `disconnected_split_at` (helper): istnieje `b ∉ T_2` z `b ∉ componentOf G T_2 s _`.
10. Niech `D = componentOf G T_2 b`. Wtedy `D ∩ {x*, y*} = ∅`:
    - element w $T_2$ nigdy nie jest w $D$ (komponenty rozlaczne z $T_2$),
    - element poza $T_2$ jest w `componentOf G T_2 s`, a `D ≠ componentOf G T_2 s`.
11. Stad `D ∩ T_1 = ∅` (bo $z^* \in T_2$, a $x^*, y^* \notin D$).
12. Z Cegly 1 zastosowanej do $T_2$: $v$ ma sasiada $d \in D$.
    `d ∉ T_1` (bo `d ∈ D`), `d` adj `v` w `G - T_1` (bo $v \in C^* \subseteq V \setminus T_1$),
    wiec `d ∈ componentOf G T_1 v = C^*` (z `mem_componentOf_of_adj`).
13. Z Cegly 2a (`componentSize_lt_of_disjoint_T1_and_witness`): $|D| < |C^*|$
    (swiadek: $v \in C^* \cap T_2$).
14. `(z^*, v, w, b)` jest wazna czworka z `witnessCost = |D| < |C^*|` —
    sprzecznosc z minimalnoscia. -/

section MainTheorem

variable [Fintype V] [DecidableEq V]

/-- **Klasyczna instancja `DecidableEq` na klasach kontrakcji**: konieczna do
typowania `(contrGraph G u v).IsKConnected k` (poprzez `IsVertexConnected` ktore
uzywa `Finset.univ \ S`). -/
noncomputable instance instDecidableEqContrVertex (u v : V) :
    DecidableEq (ContrVertex u v) :=
  Classical.decEq _

/-- **Klasyczna instancja `DecidableRel` na grafie po kontrakcji**: konieczna do
typowania `(contrGraph G u v).IsKConnected k`. -/
noncomputable instance instDecidableRelContrGraphAdj
    (G : SimpleGraph V) (u v : V) :
    DecidableRel (contrGraph G u v).Adj :=
  Classical.decRel _

/-- **Pomocniczy: warianty `disconnected_split` z ustalonym `s`**: jesli graf
$G - T$ jest niespojny i mamy `s ∉ T`, to istnieje wierzcholek `b ∉ T` poza
komponenta `s`. -/
theorem disconnected_split_at (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) {s : V} (hs : s ∉ T)
    (hSep : ¬ (G.induce ((↑T : Set V))ᶜ).Connected) :
    ∃ b : V, ∃ hb : b ∉ T, b ∉ componentOf G T s hs := by
  classical
  -- s ∈ V \ T (jako Subtype).
  haveI : Nonempty (((↑T : Set V))ᶜ : Set V) := ⟨⟨s, by simp [hs]⟩⟩
  -- Z hSep: ¬ Connected. Skoro V\T jest niepuste, ¬ Preconnected.
  have hNotPre : ¬ (G.induce ((↑T : Set V))ᶜ).Preconnected := by
    intro hPre
    apply hSep
    exact ⟨hPre⟩
  -- Z ¬ Preconnected: ∃ u v, ¬ Reachable u v.
  unfold SimpleGraph.Preconnected at hNotPre
  push_neg at hNotPre
  obtain ⟨u, v, huv⟩ := hNotPre
  -- Reachable s u OR ¬ Reachable s u; podobnie dla v.
  by_cases hsu : (G.induce ((↑T : Set V))ᶜ).Reachable
      ⟨s, by simp [hs]⟩ u
  · -- Reachable s u, więc ¬ Reachable s v (gdyby Reachable s v, to Reachable u v).
    have hsv : ¬ (G.induce ((↑T : Set V))ᶜ).Reachable
        ⟨s, by simp [hs]⟩ v := by
      intro hsv
      exact huv (hsu.symm.trans hsv)
    have hv_not : v.val ∉ T := by
      have hp := v.property
      simp only [Set.mem_compl_iff, Finset.mem_coe] at hp
      exact hp
    refine ⟨v.val, hv_not, ?_⟩
    intro hmem
    apply hsv
    have hReach := (componentOf_eq_iff_reachable G T hs hv_not).mp
      (componentOf_eq_of_mem G T hs hv_not hmem).symm
    have heq : (⟨v.val, by simp [hv_not]⟩ : (((↑T : Set V))ᶜ : Set V)) = v := by
      apply Subtype.ext; rfl
    rw [heq] at hReach
    exact hReach
  · -- ¬ Reachable s u.
    have hu_not : u.val ∉ T := by
      have hp := u.property
      simp only [Set.mem_compl_iff, Finset.mem_coe] at hp
      exact hp
    refine ⟨u.val, hu_not, ?_⟩
    intro hmem
    apply hsu
    have hReach := (componentOf_eq_iff_reachable G T hs hu_not).mp
      (componentOf_eq_of_mem G T hs hu_not hmem).symm
    have heq : (⟨u.val, by simp [hu_not]⟩ : (((↑T : Set V))ᶜ : Set V)) = u := by
      apply Subtype.ext; rfl
    rw [heq] at hReach
    exact hReach

/-- **Glowne twierdzenie Diestel 3.2.1 (Lemat 3.2.1)**:
kazdy 3-spojny graf $G \ne K^4$ zawiera krawedz $uv$ taka ze $G/uv$ jest tez 3-spojny.

Dowod (Diestel str. 45-46): zob. komentarz przed `MainTheorem`. -/
theorem IsKConnected.three_exists_contractible_edge
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.IsKConnected 3)
    (hne : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4)))) :
    ∃ u v : V, ∃ _huv : G.Adj u v,
      (contrGraph G u v).IsKConnected 3 := by
  classical
  -- |V| >= 5 (z h3 + hne).
  have hV5 : 5 ≤ Fintype.card V :=
    isKConnected_three_not_K4_card_ge_five G h3 hne
  haveI hntV : Nontrivial V := by
    rw [← Fintype.one_lt_card_iff_nontrivial]; omega
  haveI hneV : Nonempty V := hntV.to_nonempty
  -- By_contra: dla kazdej krawedzi xy, G/xy nie jest 3-spojny.
  by_contra hAll
  push_neg at hAll
  -- Pomocniczy fakt: |V/xy| = |V| - 1 ≥ 4.
  have hContrCard : ∀ x y : V, x ≠ y →
      4 ≤ Fintype.card (ContrVertex x y) := fun x y hxy => by
    rw [contrVertex_card_eq hxy]; omega
  -- Krok pomocniczy: dla kazdej krawedzi xy, istnieje swiadek `t` z {x,y,t} separator.
  have hWitness : ∀ x y : V, G.Adj x y →
      ∃ t : V, t ≠ x ∧ t ≠ y ∧
        ¬ (G.induce ((↑({x, y, t} : Finset V) : Set V))ᶜ).Connected := by
    intro x y hxy
    have hxny : x ≠ y := G.ne_of_adj hxy
    have hNot : ¬ (contrGraph G x y).IsKConnected 3 := hAll x y hxy
    have hCardC := hContrCard x y hxny
    obtain ⟨S, hScard, hSep⟩ :=
      not_isKConnected_three_extract (contrGraph G x y) hCardC hNot
    exact exists_witness_separator G hxny h3 S hScard hSep
  -- Konstrukcja poczatkowej waznej czworki.
  -- 1. Wybierz wierzcholek a0 ∈ V.
  obtain ⟨a0⟩ : Nonempty V := hneV
  -- 2. a0 ma sasiada (deg ≥ 3 > 0).
  have hdeg0 : 3 ≤ G.degree a0 := isKConnected_le_degree G h3 a0
  have hNeNbr : (G.neighborFinset a0).Nonempty := by
    rw [← Finset.card_pos, G.card_neighborFinset_eq_degree]; omega
  obtain ⟨b0, hb0_mem⟩ := hNeNbr
  rw [G.mem_neighborFinset] at hb0_mem
  have hadj0 : G.Adj a0 b0 := hb0_mem
  have hab0 : a0 ≠ b0 := G.ne_of_adj hadj0
  -- Krawedz a0 b0; swiadek c0.
  obtain ⟨c0, hc0a, hc0b, hSep0⟩ := hWitness a0 b0 hadj0
  -- |T0| = 3, |V \ T0| = |V| - 3 ≥ 2.
  have hac0 : a0 ≠ c0 := fun h => hc0a h.symm
  have hbc0 : b0 ≠ c0 := fun h => hc0b h.symm
  have hT0_card : ({a0, b0, c0} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem
        (by simp [hab0, hac0]),
      Finset.card_insert_of_notMem
        (by simp [hbc0]),
      Finset.card_singleton]
  have hCompl0 : 2 ≤ (Finset.univ \ ({a0, b0, c0} : Finset V)).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hT0_card]
    omega
  obtain ⟨d0, hd0_notT, _, _, _⟩ :=
    disconnected_split G ({a0, b0, c0} : Finset V) hCompl0 hSep0
  -- Czworka (a0, b0, c0, d0) jest wazna.
  have hValid0 : IsValidWitness G (a0, b0, c0, d0) := by
    refine ⟨hadj0, ?_, hd0_notT, hSep0⟩
    -- c0 ∉ {a0, b0}.
    simp only [Finset.mem_insert, Finset.mem_singleton]
    push_neg
    exact ⟨fun h => hac0 h.symm, fun h => hbc0 h.symm⟩
  -- 3. Wybierz minimalna czworke.
  obtain ⟨q, hq_valid, hq_min⟩ :=
    exists_min_validWitness G ⟨_, hValid0⟩
  -- Rozpakowanie q jako krotki (a1, b1, c1, d1) (rcases tuple).
  obtain ⟨a1, b1, c1, d1⟩ := q
  obtain ⟨hAdj1, hSep_witness, hD_notT, hSepRaw⟩ := hq_valid
  -- hAdj1 : G.Adj a1 b1; hSep_witness : c1 ∉ {a1, b1}; itd.
  -- W tej sekcji q nie istnieje juz jako zmienna — odwolujemy sie do (a1,b1,c1,d1).
  change G.Adj a1 b1 at hAdj1
  change c1 ∉ ({a1, b1} : Finset V) at hSep_witness
  change d1 ∉ ({a1, b1, c1} : Finset V) at hD_notT
  change ¬ (G.induce ((↑({a1, b1, c1} : Finset V) : Set V))ᶜ).Connected at hSepRaw
  -- T1 = {a1, b1, c1}.
  -- 4. Cegla 1: c1 ma sasiada v ∈ C1 = componentOf G T1 d1 hD_notT.
  have hab1 : a1 ≠ b1 := G.ne_of_adj hAdj1
  obtain ⟨v, hv_C1, hcv_adj⟩ :=
    each_separator_vertex_has_neighbor_in_C G h3 hab1 hSep_witness hD_notT hSepRaw
  -- v ∉ T1.
  have hv_notT1 : v ∉ ({a1, b1, c1} : Finset V) :=
    componentOf_disjoint G _ d1 hD_notT v hv_C1
  have hv_ne_a1 : v ≠ a1 := by intro h; subst h; exact hv_notT1 (by simp)
  have hv_ne_b1 : v ≠ b1 := by intro h; subst h; exact hv_notT1 (by simp)
  have hv_ne_c1 : v ≠ c1 := by intro h; subst h; exact hv_notT1 (by simp)
  have hc1_ne_v : c1 ≠ v := fun h => hv_ne_c1 h.symm
  -- 5. By_contra dla krawedzi c1 v.
  obtain ⟨w, hw_c1, hw_v, hSep2⟩ := hWitness c1 v hcv_adj
  -- a1, b1 nie rownaja sie z {c1, v}.
  have ha1_ne_c1 : a1 ≠ c1 := by
    intro h
    have : c1 ∈ ({a1, b1} : Finset V) := by rw [← h]; simp
    exact hSep_witness this
  have hb1_ne_c1 : b1 ≠ c1 := by
    intro h
    have : c1 ∈ ({a1, b1} : Finset V) := by rw [← h]; simp
    exact hSep_witness this
  have ha1_ne_v : a1 ≠ v := fun h => hv_ne_a1 h.symm
  have hb1_ne_v : b1 ≠ v := fun h => hv_ne_b1 h.symm
  -- 6. Wybor s ∈ {a1, b1} z s ∉ T2 = {c1, v, w}.
  have hexS : ∃ s : V, ∃ other : V,
      ({s, other} : Finset V) = ({a1, b1} : Finset V) ∧
      s ∉ ({c1, v, w} : Finset V) ∧ G.Adj s other := by
    by_cases haw : a1 = w
    · -- a1 = w, weź s = b1, other = a1.
      refine ⟨b1, a1, ?_, ?_, hAdj1.symm⟩
      · ext z; simp; tauto
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        push_neg
        refine ⟨hb1_ne_c1, hb1_ne_v, ?_⟩
        intro h
        -- b1 = w; ale a1 = w; wiec a1 = b1. Sprzecznosc.
        have : a1 = b1 := haw.trans h.symm
        exact hab1 this
    · -- a1 ≠ w, weź s = a1, other = b1.
      refine ⟨a1, b1, by rfl, ?_, hAdj1⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      push_neg
      exact ⟨ha1_ne_c1, ha1_ne_v, haw⟩
  obtain ⟨s, other, hso_eq, hs_notT2, hs_other_adj⟩ := hexS
  -- 7. disconnected_split_at: istnieje b ∉ T2 z b ∉ componentOf G T2 s.
  obtain ⟨b, hb_notT2, hb_notComp_s⟩ :=
    disconnected_split_at G ({c1, v, w} : Finset V) hs_notT2 hSep2
  -- 8. other ∉ componentOf G T2 b.
  have hOther_notD : other ∉ componentOf G ({c1, v, w} : Finset V) b hb_notT2 := by
    intro h_other_D
    have h_other_notT2 : other ∉ ({c1, v, w} : Finset V) :=
      componentOf_disjoint G _ b hb_notT2 other h_other_D
    -- componentOf b = componentOf other (z h_other_D).
    have h_b_other_eq :
        componentOf G ({c1, v, w} : Finset V) other h_other_notT2 =
        componentOf G ({c1, v, w} : Finset V) b hb_notT2 :=
      componentOf_eq_of_mem G _ hb_notT2 h_other_notT2 h_other_D
    -- componentOf s = componentOf other (przez krawedz s adj other).
    have h_s_other_eq :
        componentOf G ({c1, v, w} : Finset V) s hs_notT2 =
        componentOf G ({c1, v, w} : Finset V) other h_other_notT2 :=
      componentOf_eq_of_adj G _ hs_notT2 h_other_notT2 hs_other_adj
    -- componentOf b = componentOf s.
    have h_b_s_eq :
        componentOf G ({c1, v, w} : Finset V) b hb_notT2 =
        componentOf G ({c1, v, w} : Finset V) s hs_notT2 := by
      rw [← h_b_other_eq, ← h_s_other_eq]
    -- b ∈ componentOf b → b ∈ componentOf s, sprzecznosc z hb_notComp_s.
    have hb_in_comp : b ∈ componentOf G ({c1, v, w} : Finset V) b hb_notT2 :=
      mem_componentOf G _ b hb_notT2
    rw [h_b_s_eq] at hb_in_comp
    exact hb_notComp_s hb_in_comp
  -- s ∉ componentOf b.
  have hs_notD : s ∉ componentOf G ({c1, v, w} : Finset V) b hb_notT2 := by
    intro hs_D
    -- componentOf b = componentOf s (z hs_D).
    have h_b_s_eq :
        componentOf G ({c1, v, w} : Finset V) s hs_notT2 =
        componentOf G ({c1, v, w} : Finset V) b hb_notT2 :=
      componentOf_eq_of_mem G _ hb_notT2 hs_notT2 hs_D
    have hb_in_comp : b ∈ componentOf G ({c1, v, w} : Finset V) b hb_notT2 :=
      mem_componentOf G _ b hb_notT2
    rw [← h_b_s_eq] at hb_in_comp
    exact hb_notComp_s hb_in_comp
  -- a1 ∉ D, b1 ∉ D (z {s, other} = {a1, b1}).
  have ha1_notD : a1 ∉ componentOf G ({c1, v, w} : Finset V) b hb_notT2 := by
    have ha1_in_so : a1 ∈ ({s, other} : Finset V) := by rw [hso_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1_in_so
    rcases ha1_in_so with rfl | rfl
    · exact hs_notD
    · exact hOther_notD
  have hb1_notD : b1 ∉ componentOf G ({c1, v, w} : Finset V) b hb_notT2 := by
    have hb1_in_so : b1 ∈ ({s, other} : Finset V) := by rw [hso_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb1_in_so
    rcases hb1_in_so with rfl | rfl
    · exact hs_notD
    · exact hOther_notD
  -- 9. D ∩ T1 = ∅.
  -- Najpierw c1 ∉ D (bo c1 ∈ T2 = {c1, v, w}, D rozlaczne z T2).
  have hc1_notD : c1 ∉ componentOf G ({c1, v, w} : Finset V) b hb_notT2 := by
    intro hc1D
    have hc1_in_T2 : c1 ∈ ({c1, v, w} : Finset V) := by simp
    exact componentOf_disjoint G _ b hb_notT2 c1 hc1D hc1_in_T2
  have hD_disj_T1 : ∀ x ∈ componentOf G ({c1, v, w} : Finset V) b hb_notT2,
      x ∉ ({a1, b1, c1} : Finset V) := by
    intro x hxD hxT1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxT1
    rcases hxT1 with rfl | rfl | rfl
    · exact ha1_notD hxD
    · exact hb1_notD hxD
    · exact hc1_notD hxD
  -- 10. Cegla 1 dla T2 = {c1, v, w}: chcemy "v" jako "trzeci" element separatora.
  -- each_separator_vertex_has_neighbor_in_C wymaga T = {x, y, z}, z ∉ {x, y};
  -- bierzemy x = c1, y = w, z = v. Wtedy T = {c1, w, v} (rownosc z {c1, v, w}).
  have hT2_perm : ({c1, v, w} : Finset V) = ({c1, w, v} : Finset V) := by
    ext z; simp; tauto
  have hc1_ne_w : c1 ≠ w := fun h => hw_c1 h.symm
  have hv_notin_c1w : v ∉ ({c1, w} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    push_neg
    exact ⟨hv_ne_c1, fun h => hw_v h.symm⟩
  have hb_not_T2_perm : b ∉ ({c1, w, v} : Finset V) := by
    rw [← hT2_perm]; exact hb_notT2
  have hSep2_perm : ¬ (G.induce ((↑({c1, w, v} : Finset V) : Set V))ᶜ).Connected := by
    rw [← hT2_perm]; exact hSep2
  obtain ⟨d, hd_inComp_perm, hvd_adj⟩ :=
    each_separator_vertex_has_neighbor_in_C G h3 hc1_ne_w hv_notin_c1w
      hb_not_T2_perm hSep2_perm
  -- hd_inComp_perm : d ∈ componentOf G {c1, w, v} b _.
  have hd_notT2_perm : d ∉ ({c1, w, v} : Finset V) :=
    componentOf_disjoint G _ b hb_not_T2_perm d hd_inComp_perm
  have hd_notT2 : d ∉ ({c1, v, w} : Finset V) := by
    rw [hT2_perm]; exact hd_notT2_perm
  -- Konwersja: d ∈ componentOf G ({c1,v,w}) b hb_notT2.
  have hd_inD : d ∈ componentOf G ({c1, v, w} : Finset V) b hb_notT2 := by
    -- Strategia: oba mem_componentOf charakteryzowane przez Reachable
    -- w G.induce ((↑T)ᶜ); Set'y rowne (hT2_perm), wiec Reachable rowne.
    rw [mem_componentOf_iff_reachable G _ hb_notT2 hd_notT2]
    rw [mem_componentOf_iff_reachable G _ hb_not_T2_perm hd_notT2_perm]
      at hd_inComp_perm
    -- Set'y rowne.
    have hSet_eq : ((↑({c1, v, w} : Finset V) : Set V))ᶜ =
        ((↑({c1, w, v} : Finset V) : Set V))ᶜ := by rw [hT2_perm]
    -- Mamy Reachable w G.induce ((↑{c1,w,v})ᶜ); chcemy Reachable w G.induce ((↑{c1,v,w})ᶜ).
    -- Przez convert.
    convert hd_inComp_perm using 4 <;> rw [hT2_perm]
  -- 11. d ∉ T1.
  have hd_notT1 : d ∉ ({a1, b1, c1} : Finset V) := hD_disj_T1 d hd_inD
  -- 12. d ∈ C1.
  have hd_inC1 : d ∈ componentOf G ({a1, b1, c1} : Finset V) d1 hD_notT := by
    have heqV : componentOf G ({a1, b1, c1} : Finset V) v hv_notT1 =
        componentOf G ({a1, b1, c1} : Finset V) d1 hD_notT :=
      componentOf_eq_of_mem G _ hD_notT hv_notT1 hv_C1
    rw [← heqV]
    -- d ∈ componentOf G T1 v hv_notT1, bo d adj v (przez hvd_adj).
    have hdv_adj : G.Adj d v := hvd_adj.symm
    exact mem_componentOf_of_adj G _ hv_notT1 hd_notT1 hdv_adj.symm
  -- 13. v ∈ T2.
  have hv_T2 : v ∈ ({c1, v, w} : Finset V) := by simp
  -- 14. Z Cegly 2a: |D| < |C1|.
  -- componentSize_lt_of_disjoint_T1_and_witness wymaga aby T2-anchor `d_anchor`
  -- byl w C1. Mamy `d ∈ componentOf G T2 b` i `d ∈ C1`. Przyjmijmy `d` jako anchor.
  -- Wtedy componentOf G T2 d hd_notT2 = componentOf G T2 b hb_notT2.
  have hCompEq :
      componentOf G ({c1, v, w} : Finset V) d hd_notT2 =
      componentOf G ({c1, v, w} : Finset V) b hb_notT2 :=
    componentOf_eq_of_mem G _ hb_notT2 hd_notT2 hd_inD
  have hD_disj_T1_d : ∀ x ∈ componentOf G ({c1, v, w} : Finset V) d hd_notT2,
      x ∉ ({a1, b1, c1} : Finset V) := by
    intro x hxD; rw [hCompEq] at hxD; exact hD_disj_T1 x hxD
  have hSize_lt_d :
      componentSize G ({c1, v, w} : Finset V) d hd_notT2 <
      componentSize G ({a1, b1, c1} : Finset V) d1 hD_notT :=
    componentSize_lt_of_disjoint_T1_and_witness G
      ({a1, b1, c1} : Finset V) ({c1, v, w} : Finset V)
      hD_notT hd_notT2 hD_disj_T1_d hd_inC1 hv_C1 hv_T2
  -- componentSize G T2 d = componentSize G T2 b (z hCompEq).
  have hSize_eq :
      componentSize G ({c1, v, w} : Finset V) d hd_notT2 =
      componentSize G ({c1, v, w} : Finset V) b hb_notT2 := by
    unfold componentSize componentFinsetOf
    rw [hCompEq]
  have hSize_lt :
      componentSize G ({c1, v, w} : Finset V) b hb_notT2 <
      componentSize G ({a1, b1, c1} : Finset V) d1 hD_notT := by
    rw [← hSize_eq]; exact hSize_lt_d
  -- 15. (c1, v, w, b) jest wazna czworka, witnessCost < witnessCost (a1,b1,c1,d1).
  have hValidNew : IsValidWitness G (c1, v, w, b) := by
    refine ⟨hcv_adj, ?_, hb_notT2, hSep2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    push_neg
    exact ⟨hw_c1, hw_v⟩
  have hCost_new : witnessCost G (c1, v, w, b) =
      componentSize G ({c1, v, w} : Finset V) b hValidNew.2.2.1 :=
    witnessCost_of_valid G _ hValidNew
  -- Stara czworka (a1, b1, c1, d1).
  have hValidOld : IsValidWitness G (a1, b1, c1, d1) :=
    ⟨hAdj1, hSep_witness, hD_notT, hSepRaw⟩
  have hCost_old : witnessCost G (a1, b1, c1, d1) =
      componentSize G ({a1, b1, c1} : Finset V) d1 hValidOld.2.2.1 :=
    witnessCost_of_valid G _ hValidOld
  have hLt' : witnessCost G (c1, v, w, b) < witnessCost G (a1, b1, c1, d1) := by
    rw [hCost_new, hCost_old]
    exact hSize_lt
  exact absurd (hq_min (c1, v, w, b) hValidNew) (by omega)

end MainTheorem

end EdgeContraction

end SimpleGraph
