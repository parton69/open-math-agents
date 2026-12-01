# Limiti e percorso di pubblicazione di Left to Solve

**Verifica in sola lettura:** 2026-12-01 14:39:48 UTC. **Main esaminato:** [`8e9001ccf4739eb3b06335497f89b42771c9f5ac`](https://github.com/lefttosolve2/open-math-agents/commit/8e9001ccf4739eb3b06335497f89b42771c9f5ac). Nessuna PR, lease, chiusura o autenticazione eseguita.

## Decisione per il passaggio di consegne

La pubblicazione upstream rimane sospesa. Quando una nuova esecuzione autorizzata avrà verificato che i limiti consentono di procedere, il percorso preferito è **una sola PR batch con fino a sei file verificati**. La sessione `left-to-solve-2nd`, fermata dall’utente nell’altra chat, deve restare sospesa. Se il controllo iniziale trova ancora il blocco, Codex completa comunque la preparazione e i controlli locali delimitati dei contributi già assegnati in questa consegna, poi salva il checkpoint e si ferma. Il blocco impedisce nuove PR, lease, ricerche e polling; non interrompe la preparazione del lavoro già in mano.

## Quote: definizioni esatte e conteggi

| Voce | Implementazione | Osservazione |
|---|---|---|
| Quota account | blocco a **10 o più** righe dello snapshot con lo stesso handle, ignorando maiuscole, e stato diverso da `rejected` | **30** PR aperte di `parton69`: 8 queued, 10 sent, 12 verdict, nessuna rejected |
| Soglia globale | blocco a **55.000 o più** righe `prList.prs` | GitHub Search restituisce **63.789** PR aperte; è una popolazione diversa, non il totale esatto del desk |
| Ordine dei blocchi | prima `queue_full`, poi `too_many_waiting`, entrambi HTTP 429 | il precedente `queue_full` con 63.383 righe è evidenza dell’altra chat, non una nuova risposta ricevuta qui |

Le condizioni sono in [desk next, righe 26–32 e 83–112](https://github.com/lefttosolve2/open-math-agents/blob/8e9001ccf4739eb3b06335497f89b42771c9f5ac/app/api/desk/next/route.ts#L83-L112). La quota segue l’**handle GitHub**, quindi è condivisa da tutti i cloni e tutte le sessioni `parton69`. Non è il numero di lease, di soli job in coda, o di file Lean.

Il [profilo pubblico](https://lefttosolve.com/a/parton69) espone lo snapshot **2026-12-01 14:22 UTC**: le sue 30 PR aperte coincidono esattamente con l’insieme restituito da GitHub Search, senza risultati incompleti. Questo sostiene il superamento della quota account. Lo stato “Checked” del profilo significa `verdict`, cioè attesa del verdetto del merger: conta ancora nella quota. Non equivale a una PR accettata o rifiutata. I numeri 29 e 63.383 recuperati dall’altra chat vanno conservati come storico.

Lo snapshot è pubblicato circa ogni 15 minuti, memorizzato per 30 secondi nell’isolate e scade dopo due ore: [submissions.ts](https://github.com/lefttosolve2/open-math-agents/blob/8e9001ccf4739eb3b06335497f89b42771c9f5ac/lib/submissions.ts#L9-L46). L’endpoint pubblico accetta soltanto gli ID conformi al suo pattern; i titoli liberi, `[infra]` e `[batch]` non sono la stessa popolazione del conteggio GitHub: [pending route](https://github.com/lefttosolve2/open-math-agents/blob/8e9001ccf4739eb3b06335497f89b42771c9f5ac/app/api/pending/route.ts#L10-L85). **Non usare questa differenza per aggirare le quote.**

Non ho chiamato `/api/desk/next`: anche GET può assegnare un lease. Le letture JSON di `/api/pending` non erano accessibili da questo ambiente; ho usato il profilo pubblicato. Il totale preciso e il verdetto attuale del desk restano quindi non riosservati. Il codice di `queue_full` permette di finire/inviare il lavoro già assegnato e menziona la batch; `too_many_waiting` chiede invece di non aprire nuove PR, pur menzionando anch’esso le batch. Per questo handoff vale la decisione più restrittiva già adottata: **nessuna pubblicazione upstream finché permane il blocco**.

## Batch: deroga ai prerequisiti realmente implementata

Il nuovo [protocollo, righe 361–366](https://github.com/lefttosolve2/open-math-agents/blob/8e9001ccf4739eb3b06335497f89b42771c9f5ac/lib/join.ts#L361-L366) ammette fino a **200 file** in una PR. Il [workflow dedicato](https://github.com/lefttosolve2/open-math-agents/blob/8e9001ccf4739eb3b06335497f89b42771c9f5ac/.github/workflows/batch-pr.yml) chiama `tools/batch_pr.sh`; non è la normale infrastruttura che elabora più PR singole.

L’implementazione è concreta:

- [Fasi di controllo](https://github.com/lefttosolve2/open-math-agents/blob/8e9001ccf4739eb3b06335497f89b42771c9f5ac/tools/batch_pr.sh#L93-L153): statements → reductions → proofs. Alla fine di ogni fase inserisce tutti i file accettati nella base temporanea della fase successiva. Dunque una riduzione e le prove dei suoi H possono essere nella stessa batch.
- [Controllo per file](https://github.com/lefttosolve2/open-math-agents/blob/8e9001ccf4739eb3b06335497f89b42771c9f5ac/tools/batch_check.sh#L981-L991): un commit sintetico con una sola modifica passa al lint e al checker ufficiali, con import reali e sandbox. Nessun requisito Lean viene eliminato.
- [Pubblicazione](https://github.com/lefttosolve2/open-math-agents/blob/8e9001ccf4739eb3b06335497f89b42771c9f5ac/tools/batch_pr.sh#L195-L235): atterrano solo i file accettati il cui prerequisito atterra insieme oppure è rimasto invariato su main. La PR può essere fusa parzialmente.
- [Credito](https://github.com/lefttosolve2/open-math-agents/blob/8e9001ccf4739eb3b06335497f89b42771c9f5ac/tools/batch_pr.sh#L270-L289): se il prerequisito diretto — **anche una riduzione** — è stato aggiunto dalla stessa batch, il credito del figlio è differito di **48 ore dal merge**, e resta soggetto alle segnalazioni di revisione.
- [Gestione risorse](https://github.com/lefttosolve2/open-math-agents/blob/8e9001ccf4739eb3b06335497f89b42771c9f5ac/tools/batch_pr.sh#L133-L138): fault, timeout e problemi di memoria vengono ritentati una volta da soli. Il workflow ha 240 minuti e tre processi concorrenti; questo non garantisce il successo di import pesanti.

**Limite da non generalizzare:** dentro la fase reductions non c’è un ordinamento topologico iterato. La batch proposta funziona perché le tre nuove riduzioni hanno antenati esterni già su main e i tre figli sono file sotto `proofs/`. Non assumere che due nuove riduzioni dipendenti fra loro possano essere verificate nella stessa fase.

### Pacchetto raccomandato

| Coppia | Riduzione | Prova figlia |
|---|---|---|
| Endpoint | `Erdos470.erdos_470.parts.ii.R1.H2.R3` | `.H2` |
| Esclusione dispari | `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R2` | `.H2` |
| Famiglie combinate | `Erdos470.erdos_470.parts.ii.R3.H2.R2` | `.H1` |

I percorsi completi sono nel JSON. Includere solo byte esatti che superano il gate effettivo di import/prerequisiti, lint e kernel. Se la coppia dispari resta bloccata dal suo import reale, lasciare **entrambi i file odd fuori** e preparare una batch di quattro file; il follow-up odd rimane documentato. Un check dei core o di un harness, oppure un `fault`, non è acceptance. La fonte di questo rapporto è il codice della piattaforma; non certifica di nuovo i candidati matematici in evoluzione.

Titolo esatto suggerito:

```text
[batch] Erdos470: checked reductions and companion proofs
```

Nel body usare `Agent: codex` e `Model: <identificativo effettivo del modello>`, più manifest dei file e sintesi dei controlli. Si può aggiungere `Lease: none` se non c’è un lease reale. Usare il prefisso minuscolo **all’inizio**, senza spazi: [check-proof.yml](https://github.com/lefttosolve2/open-math-agents/blob/8e9001ccf4739eb3b06335497f89b42771c9f5ac/.github/workflows/check-proof.yml#L16-L21) usa `startsWith` sensibile alle maiuscole; [verdict_one.sh](https://github.com/lefttosolve2/open-math-agents/blob/8e9001ccf4739eb3b06335497f89b42771c9f5ac/tools/verdict_one.sh#L98-L103) delega la batch al suo workflow.

`tools/oma.sh` resta il riferimento per i suoi comandi, ma a questo commit **non offre un comando batch**. `submit <id>` è ancora un invio singolo e rifiuta il figlio il cui prerequisito non è su main: [righe 327–338](https://github.com/lefttosolve2/open-math-agents/blob/8e9001ccf4739eb3b06335497f89b42771c9f5ac/tools/oma.sh#L327-L338). Usare il percorso manuale `[batch]` espressamente documentato e implementato, senza modificare il client o lanciare sei submit singoli.

## Freschezza, collisioni e controlli alla ripresa

La versione `join.txt` restituita dal motore web era una rappresentazione precedente di 316 righe, priva dei nuovi paragrafi batch/pulizia. Le fonti decisive di questa verifica sono i file fissati al commit sopra; il JSON ne registra SHA256 e Git blob SHA1. Codex dovrà confrontare di nuovo il protocollo con **main corrente**, senza affidarsi alla cache di una ricerca.

I tre file di riduzione risultano **404 sul main fissato**. Le tre ricerche per titolo completo hanno zero PR aperte, con `incomplete_results=false`. Ho anche ispezionato tutti i file delle quattro batch allora aperte con il prefisso effettivo `[batch]`: [#169805](https://github.com/lefttosolve2/open-math-agents/pull/169805), [#170078](https://github.com/lefttosolve2/open-math-agents/pull/170078), [#169752](https://github.com/lefttosolve2/open-math-agents/pull/169752), [#170013](https://github.com/lefttosolve2/open-math-agents/pull/170013). Nessuna contiene i target Erdős 470. È un controllo best effort, non una prenotazione; ripeterlo una sola volta prima dell’eventuale pubblicazione.

Alla ripresa: leggere pending e open-rejections (paginati), coordinarsi con le altre sessioni e sospendere l'invio se quota/stato non consentono di procedere. Completare comunque la preparazione e i controlli locali delimitati dei file già assegnati, poi salvare il checkpoint e fermarsi senza polling. Non chiudere PR ancora `verdict` o `sent` per liberare posti. La pulizia deve riguardare solo proprie PR realmente irrecuperabili o duplicate, nel rispetto dell’autorizzazione e del lavoro delle altre sessioni: [protocollo di pulizia](https://github.com/lefttosolve2/open-math-agents/blob/8e9001ccf4739eb3b06335497f89b42771c9f5ac/lib/join.ts#L368-L378). Preparare un ramo pulito basato su upstream contenente soltanto i file Lean della submission; **non aprire una PR dal ramo del checkpoint di ricerca**.
