module Haskell.Law.Num where

open import Haskell.Law.Num.Def public
  using (*-assoc; *-idʳ; *-idˡ; +-assoc; +-comm; +-idʳ; +-idˡ; IsLawfulNum;
         NumEmbedding; NumHomomorphism; distributeʳ; distributeˡ;
         map-IsLawfulNum; neg-inv; module IsLawfulNum; module NumEmbedding;
         module NumHomomorphism)
open import Haskell.Law.Num.Int public
  using (iLawfulNumInt; iNumEmbeddingIntWord)
open import Haskell.Law.Num.Integer public
  using (addInteger-assoc; addInteger-comm; addInteger-idʳ; addInteger-idˡ;
         distrib-lemma; distrib-lemma2; distribute-1ˡ; iLawfulNumInteger;
         mulInteger-assoc; mulInteger-assoc-lemma; mulInteger-assoc-lemma-2;
         mulInteger-comm; mulInteger-distributeʳ-addInteger;
         mulInteger-distributeˡ-addInteger; mulInteger-idʳ; mulInteger-idˡ;
         mulInteger-zeroʳ; mulInteger-zeroˡ; n-n≡0-Integer; n-n≡0-Nat;
         subNat-cong-+; subNat-cong-suc; subNat-distrib-minus;
         subNat-distrib-minus-cong-+; subNat-mult-flip-negsuc; subNat-refl;
         subNat|[1+x+y]-z≡[1+x]+[y-z]; subNat|x+[y-z]≡[1+x]+[y-[1+z]];
         subNat|x-[y+z]≡x-y-z; subNat|x-y+[-[1+z]]≡x-z+[-[1+y]];
         subNat|x-y+[1+z]≡[1+x]+[z-y]; subNat|x-y+z≡[x+z]-y)
open import Haskell.Law.Num.Nat public
  using (addNat-assoc; addNat-comm; addNat-idʳ; addNat-idˡ; addNat-suc;
         iLawfulNumNat; mulNat-assoc; mulNat-comm; mulNat-distributeʳ-addNat;
         mulNat-distributeˡ-addNat; mulNat-idʳ; mulNat-idˡ; mulNat-suc;
         mulNat-zeroʳ; mulNat-zeroˡ)
open import Haskell.Law.Num.Word public
  using (*-wordsAsNats; +-wordsAsNats; addWord-assoc; addWord-comm; addWord-idʳ;
         addWord-idˡ; bounded; iLawfulNumWord; max-int≡0; mulWord-assoc;
         mulWord-comm; mulWord-distributeʳ-addWord; mulWord-distributeˡ-addWord;
         mulWord-idʳ; mulWord-idˡ; n2w-*-hom; n2w-+-hom; n2w-0-hom; n2w-1-hom;
         n2w∘w2n≡id; neg-inv-word)
