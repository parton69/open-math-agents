# Erdős 470: consegna a Codex del 1 dicembre 2026

## Obiettivo e stato della pubblicazione

Questo pacchetto riprende la ricerca sui weird numbers svolta per Maurizio Parton
(`parton69`) dopo l'interruzione della chat. Contiene i nuovi sorgenti e le
verifiche, insieme alle istruzioni per completare la pubblicazione su
`lefttosolve2/open-math-agents`.

**Nessuna nuova PR upstream è stata aperta da questa sessione.** Due riduzioni
sono già salvate in rami del fork e l'intero archivio precedente è pubblicato.
Le operazioni mancanti sono verifiche finali, preparazione delle prove figlie e
invio secondo il protocollo aggiornato. Il problema 470 non è stato risolto.

Il cambiamento operativo principale è il supporto ufficiale alle **PR batch**:
più file finiti possono essere inviati insieme, anche una riduzione e la prova
di una sua ipotesi. La vecchia regola di una sola aggiunta per PR rimane nei
documenti storici del pacchetto; per una nuova pubblicazione si deve leggere
il protocollo corrente e il rapporto `platform/platform-limits.md`.

Al commit del protocollo esaminato, `tools/oma.sh submit <id>` gestisce ancora
un solo file e non offre un comando batch. La batch segue il percorso manuale
documentato, con il prefisso minuscolo esatto `[batch]` all'inizio del titolo.
Il credito di una prova o riduzione il cui prerequisito diretto — anche una
riduzione — è aggiunto nella stessa batch viene differito di **48 ore dal
merge**, e resta soggetto alle segnalazioni di revisione.

Il desk blocca nuove assegnazioni quando lo snapshot contiene **10 o più PR
non rifiutate** dello stesso handle. La quota è condivisa da tutte le sessioni
che pubblicano come `parton69`, anche future e su altre macchine. La soglia
globale è **55.000 righe dello snapshot di PR del merger**, una popolazione
filtrata che non coincide con ogni PR aperta su GitHub. I conteggi fotografati
nel rapporto sono dati temporanei, non condizioni garantite all'esecuzione.

Per questa consegna si adotta la regola operativa di non aprire PR upstream
mentre quota o coda restano bloccate, incluse le batch. Se il controllo
preliminare trova ancora il blocco o non permette di verificarne lo stato,
completare comunque la preparazione e i controlli locali delimitati dei
contributi già assegnati in questa consegna, poi salvare il checkpoint e
fermarsi. Il blocco non autorizza nuove PR, lease, ricerche o polling.
La sessione `codex/lefttosolve-2nd`, già sospesa dall'utente, deve restare
sospesa. Un clone separato protegge i file locali, ma non riserva una quota
di pubblicazione e non autorizza a intervenire sulle altre sessioni.

## Cosa leggere per primo

1. `CODEX_PROMPT.md`: istruzioni operative complete e autorizzazione già data.
2. `platform/platform-limits.md`: regole aggiornate, batch, soglie e fonti.
3. `STATUS.json`: elenco dei contributi e stato puntuale delle verifiche.
4. `new_research/combined-reduction/HANDOFF.md`: nuova riduzione e guard dei tipi.
5. `diagnostics/diagnosis-handoff.md`: causa candidata del rallentamento dell'antenato odd.

`SHA256SUMS` identifica i file congelati. I log contengono percorsi della
macchina di sviluppo come metadati storici; non vanno eseguiti letteralmente
su un'altra macchina.

## Materiale precedente già disponibile nel fork

| Contributo | Ramo | Commit immutabile |
|---|---|---|
| Riduzione endpoint sui gap tra primi | `oma/erdos470-endpoint-gap-20261201` | `547db67c59c489844b41c514b8e79c714ae953d0` |
| Riduzione odd ad alta valutazione 3-adica | `oma/erdos470-odd-high-valuation-20261201` | `9640c4315f44f49096f56f7871b650a24f883565` |
| Archivio completo v3, 683 file | `research/weird470-continuation-20261201` | `a367b4a6568d53fa2301daede5a8d89728f3e6d8` |

Entrambi i rami scientifici partono da upstream
`ad2a4553f528e01e56f6905469ea2c8a969292b3` e aggiungono esattamente il
rispettivo file di riduzione. Non sono PR e non sono risultati già integrati
nell'albero pubblico.

L'archivio v3 si trova in
`research/weird470-integration-2026-11-30/`. I suoi 683 file sono stati
ricontrollati byte per byte dopo la pubblicazione. Conserva gli stati storici
senza riscriverli: le precisazioni più recenti sono in questo pacchetto.

La baseline precedente, `research/weird470-refinements/` al commit
`1b336a16f104e26ce73e92331e618413c7c11a27`, è rimasta invariata.

## Contributi da portare al verificatore

### A. Endpoint dei gap tra primi

File di riduzione:
`reductions/Erdos470.erdos_470.parts.ii.R1.H2.R3.lean`.

La H1 chiede eventualmente `6*g*(g-2) <= p` per primi consecutivi `p<q`, con
`g=q-p`. La H2 è una scelta aritmetica di scale, già dimostrata da
`arithmeticStep` nel file. La riduzione prova il target esatto del genitore.

Il sorgente di 13.699 byte, SHA-256
`75e33229feb9bbf892d89f9bd35a11ff387388e5b2d759cc7fe07f8ac45219d6`, ha
superato il checker ufficiale locale non modificato nella sessione precedente.
Il verdetto pertinente è **`endpoint-shifted-verdict.json`**, non il verdetto
della precedente bozza con `6*g^2`. Prima di pubblicare, ricontrollare il
protocollo e il parent attuali.

La prova figlia già preparata è
`catalogue-submissions/awaiting-parent-merge/Erdos470.erdos_470.parts.ii.R1.H2.R3.H2.lean`
nell'archivio v3. Può accompagnare la riduzione in una batch verificata; come
PR singola richiede che il genitore sia già su upstream main.

**La H1 sui gap resta aperta.** Questo contributo è una riduzione condizionata.

### B. Due famiglie complementari e una sola ipotesi aperta sui primi

Il sorgente canonico è
`new_research/combined-reduction/Erdos470.erdos_470.parts.ii.R3.H2.R2.lean`.
Usare questa versione con **due ipotesi**, non la vecchia bozza solo sopra
la scala cubica, né il draft intermedio con tre ipotesi.

Poni `x=2^m`, con `m>=4`. Le due costruzioni sono:

| Famiglia | Finestra | Primo fattore candidato P | Secondo fattore candidato Q |
|---|---|---|---|
| Sopra la scala cubica | `c>=3`, `x>=c^3-c+3` | `x^3+x^2-(c+1)*x+c^3+c^2-c` | `(x+c)*(P+1)+1` |
| Sotto la scala cubica | `c>=2`, `x>=c^3+c-1` | `x^3+x^2+c*x+c^2-c^3+1` | `(x-c)*(P+1)+1` |

Per ciascuna famiglia la parte aritmetica è dimostrata in Lean: se P e Q sono
primi, `2^(3*m-1)*P*Q` è weird primitivo. La nuova H1 riunisce i due criteri
aritmetici; la H2 chiede coppie di valori primi in almeno una delle due
finestre per scale arbitrariamente grandi. **La H2 rimane aperta.**

La prova figlia è ora assemblata in un singolo file di 20.067 byte:
`new_research/combined-child/proofs/Erdos470.erdos_470.parts.ii.R3.H2.R2.H1.lean`.
Ha superato il lint invariato, la compilazione contro il parent reale, il
guard del tipo esatto e l'audit degli assiomi. Il checker completo
`tools/check.sh` rimane da eseguire sia per la riduzione sia per la figlia.

I nuovi esempi certificati, senza rivendicare un primato o una prima scoperta,
sono:

| Parametri | p | q | Certificato Lucas |
|---|---:|---:|---:|
| `m=24, c=157` | `4722366764341975018609` | `79228908648168414443901911531` | 28 nodi |
| `m=15, c=8` | `35185446092353` | `1152675213985517041` | 13 nodi |

Le primalità e la weirdness primitiva di entrambi gli esempi hanno prove Lean
con soli assiomi standard. I certificati sono anche verificabili con Python
e aritmetica intera esatta, senza SymPy nella fase di verifica.

Per la prima famiglia sono inoltre verificati in Lean coprimalità,
irriducibilità della cubica per `x>0`, irriducibilità della quartica per x
pari e ammissibilità locale per ogni intero x. I rafforzamenti su carta e il
sorgente sperimentale `VariableCQuartic.lean` non vanno promossi a risultati
formalizzati: l'ultimo è **non compilato**.

La ricerca bibliografica confronta le famiglie con criteri sufficienti di
Pajunen, con il sibling di Koa e con Amato–Hasler–Melfi–Parton. Le separazioni
sono documentate rispetto a quei criteri specifici. Non costituiscono una
certificazione esaustiva di novità. La mancanza di un divisore primo fisso,
l'irriducibilità e i campioni numerici non provano l'infinità nella finestra
finita che varia con x.

### C. Riduzione odd e classificazione compatta

Prefisso della riduzione:
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R2`.

La riduzione di 9.627 byte, SHA-256
`0a9714499dd391fe2776ff3de5f7fc34de692337cdad3f35a25f7f02b6c1d70c`,
separa il caso `3 <= v_3(b) < 17` dalla classificazione di quello con
`17 <= v_3(b) < 20`. Conserva tutte le ipotesi strutturali del genitore.
I due interi risultanti hanno testimoni espliciti di rappresentazione
dell'eccesso come somma di divisori.

Il development harness della riduzione è passato. Il checker ufficiale si
era fermato prima di compilarla, durante la preparazione di un antenato.
**Non c'è un verdetto ufficiale positivo per questa riduzione.**

La candidata figlia H2 è nell'archivio v3, cartella
`catalogue-submissions/compact-classification/`. È lunga 507.400 byte,
SHA-256 `62a02a48b75d35caaf33102ca8d6c078ebcb78a858d39e908b1de24ccba00438`.
Ha superato il completo development harness del tipo esatto in 1.264,35
secondi, con picco RSS di 6.388.492 KB e soli assiomi standard. Questo non
certifica le risorse con la vera catena di import della piattaforma.

È disponibile un esperimento mirato sul primo antenato: due annotazioni
esplicite `n : Nat` nei binders fanno terminare la copia controllata, mentre
l'originale non termina entro il confronto osservativo. Il candidato e la
patch sono in `diagnostics/`; il sorgente canonico e le sue cache non sono
stati alterati. **Non usare oggetti diagnostici come cache ufficiale e non
inserire automaticamente questa correzione in una batch matematica.**

La piccola prova `PrimeSqrt.lean` è un possibile ingrediente per un'eventuale
ottimizzazione del certificato. È verificata isolatamente, ma non è stata
integrata né misurata sul certificato completo.

Il risultato non costituisce un nuovo record di esclusione dei weird
dispari. Non modifica la PR precedente #149992.

## Ambiente e riproduzione

- Lean `leanprover/lean4:v4.33.1`.
- formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- Opzioni strette: `-DautoImplicit=false -DrelaxedAutoImplicit=false`.
- Assiomi ammessi: `propext`, `Classical.choice`, `Quot.sound`.

Il ripristino autentico di FC 470 è terminato con exit 0. I nuovi risultati
sono stati compilati in cartelle separate dai due cloni Codex dell'utente.

In un ambiente preparato ai pin sopra, `tools/reproduce_research.py` ricopia
le fonti in una nuova directory di build, ne registra gli hash prima di
Lean e lascia intatto il pacchetto. Richiede i percorsi `--formal-conjectures`,
`--lean-bin`, `--output`; `--catalogue` aggiunge il parent e il wrapper
combinato. La baseline predefinita è il pacchetto v3 nella cartella sorella.
Lo script è un aiuto di riproduzione, non sostituisce `tools/check.sh`.

`tools/verify_certificates.py` verifica entrambi i certificati Lucas senza
librerie esterne. `tools/scan_below_cube.py` riproduce il campione della
famiglia complementare: 49.960 parametri, 48 coppie prime o probabilmente
prime. SymPy 1.14.0 è usato solo per l'esplorazione; i grandi risultati
non certificati del campione restano esplicitamente probabilmente primi.

## Confini di fiducia e del risultato

I vecchi risultati di densità uno restano nella v3 con il loro confine
formale preciso: la specializzazione e le parti algebriche sono in Lean,
mentre `PolynomialPowerValueFiniteness` è un parametro esplicito, non un
teorema generale già dimostrato in Lean. Nessun parametro aperto va sostituito
con un nuovo assioma o nascosto nella descrizione della pubblicazione.

Questa consegna distingue sempre cinque stati: argomento su carta, test
numerico, prova Lean di sviluppo, checker locale ufficiale, accettazione e
merge upstream. Passare uno stato non implica aver passato il successivo.
