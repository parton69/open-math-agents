# Prompt da dare alla sessione Codex incaricata della pubblicazione

Riprendi il lavoro su Erdős 470 e sui weird numbers per Maurizio Parton,
GitHub `parton69`. Il compito è completare e pubblicare i contributi già
preparati, rispettando le regole attuali di Left to Solve e i limiti della
coda. Sei autorizzato alle verifiche, ai commit nel mio fork e alle PR
appropriate. Procedi senza domande intermedie; chiedi solo un'autorizzazione
tecnica concretamente necessaria che non risulti già concessa.

## 1. Recupera la consegna e isola il lavoro

Leggi integralmente `README.md`, `STATUS.json`, `platform/platform-limits.md`
e i rapporti pertinenti in `research/weird470-handoff-2026-12-01/` del fork
`parton69/open-math-agents`, ramo `research/weird470-continuation-20261201`.
Se il messaggio che accompagna questo prompt indica un commit della consegna,
usa quel commit immutabile. Verifica `SHA256SUMS`.

L'archivio precedente completo è nel medesimo ramo, sotto
`research/weird470-integration-2026-11-30/`, introdotto dal commit
`a367b4a6568d53fa2301daede5a8d89728f3e6d8`.

Lavora in un clone indipendente dedicato, per esempio
`codex/lefttosolve-publication-20261201`, con rami nuovi e un ambiente Lean
proprio. Se il percorso è già occupato, ispezionalo e scegli un nuovo nome.
Non alterare `codex/lefttosolve` né `codex/lefttosolve-2nd`, i loro processi,
worktree, cache o rami. La seconda sessione è stata sospesa: non riattivarla.
Possono essere attive o partire altre sessioni dello stesso account: non
dedurre un'esclusiva di pubblicazione dall'isolamento del clone. Usa gli
eventuali meccanismi di coordinamento già presenti senza modificare o
riavviare le altre sessioni, né i loro AGENTS.md o RESUME.md.
Usa solo configurazioni locali; non modificare la configurazione globale di
Git, elan, GitHub CLI o cache. Non usare force push, reset distruttivi,
`thanos`, né spostare il main del fork. Non modificare la PR #149992.

Controlla una volta `gh auth status` e gli accessi necessari. Usa la sessione
già autenticata; non chiedere token in chat. Un blocco di rete o di permessi
non va affrontato ripetendo il login. Conserva il lavoro pronto e riferisci
il blocco preciso se servisse un intervento dell'utente.

## 2. Rileggi le regole attuali prima di qualunque invio

Aggiorna dal main di `lefttosolve2/open-math-agents`. Leggi le istruzioni
applicabili, il protocollo attuale, `tools/oma.sh`, il checker e il supporto
batch. I vecchi README e verdetti sono evidenza storica, non istruzioni
per ignorare i cambiamenti successivi.

Al checkpoint del 1 dicembre il desk blocca nuove assegnazioni con **10 o
più righe non rifiutate** dello stesso handle nello snapshot del merger e
con **55.000 o più righe globali** di quello snapshot. Non sono necessariamente
i conteggi di tutte le PR aperte di GitHub; anche `sent` e `verdict` contano
nella quota personale, mentre `rejected` è escluso. Le quote appartengono
all'account `parton69`, non al clone o alla singola sessione, e includono
le altre sessioni presenti o future. Controlla una volta lo stato corrente
tramite `/api/pending?handle=parton69`, la vista delle reiezioni aperte
(seguendo la paginazione) e le fonti specificate nel rapporto. Non usare
`/api/desk/next` o `tools/oma.sh next` come semplici sonde della coda: possono
assegnare un nuovo lease.

Per questa consegna, se il conto personale è almeno al limite, il desk
segnala `queue_full`, una regola vigente impedisce nuovi invii o lo stato
non è verificabile, **non aprire nuove PR, neppure draft o batch**. Conserva
il materiale già pronto e completa comunque la preparazione e i controlli
locali delimitati dei contributi già assegnati qui, secondo le sezioni 3–4:
la quota blocca l'invio, non questo lavoro già in mano. Poi salva un
checkpoint e `RESUME.md` con gli esiti e il controllo per riprendere, e
fermati. Non acquisire nuovi lease e non avviare polling, automazioni o
nuove ricerche. Non chiudere PR valide o lavoro delle altre sessioni per
liberare artificiosamente un posto. Le vere reiezioni vanno prima lette e
attribuite alla sessione che le gestisce; non duplicarle.

## 3. Prepara una batch coerente con i contributi pronti

Il nuovo protocollo permette una PR dal titolo `[batch] ...`, fino a 200
file Lean, anche con una riduzione e le relative prove figlie. Il codice
controlla statements, poi reductions, poi proofs; le riduzioni accettate
sono disponibili alla fase proofs. Il credito di una prova o riduzione il
cui prerequisito diretto — anche una riduzione — è aggiunto nella stessa
batch viene differito di **48 ore dal merge della batch**, e resta soggetto
alle segnalazioni di revisione. Verifica che questo supporto sia ancora
attivo nel checker e nel merger correnti.

Al commit del protocollo esaminato, `tools/oma.sh submit <id>` è ancora un
invio singolo e richiede il prerequisito su upstream main; non offre un
comando batch. Per la batch usa il percorso manuale documentato, senza
modificare il client per sopprimere controlli e senza eseguire un submit
singolo per ciascun file. La disponibilità del genitore nella batch deve
essere verificata tramite le basi delle fasi effettive del checker.

Preferisci **una sola batch per i file pronti di questa consegna**. Non
aprire anche PR singole per gli stessi file. Nessuna delle tre nuove
riduzioni qui proposte dipende da un'altra nuova riduzione: i loro genitori
devono già esistere su main. Non estendere questo schema a catene di nuove
riduzioni dipendenti senza verificare l'ordinamento effettivamente gestito.

Recupera i due sorgenti già pubblicati senza contaminarli con documentazione:

- Endpoint: commit `547db67c59c489844b41c514b8e79c714ae953d0`, ramo
  `oma/erdos470-endpoint-gap-20261201`, riduzione
  `Erdos470.erdos_470.parts.ii.R1.H2.R3`.
- Odd: commit `9640c4315f44f49096f56f7871b650a24f883565`, ramo
  `oma/erdos470-odd-high-valuation-20261201`, riduzione
  `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R2`.
- Nuova combinata: il file canonico in
  `new_research/combined-reduction/Erdos470.erdos_470.parts.ii.R3.H2.R2.lean`,
  con H1 aritmetica per entrambe le famiglie e H2 aperta sui valori primi.

La batch completa avrebbe queste tre riduzioni e tre prove figlie:
endpoint `.H2`, odd `.H2`, combinata `.H1`. I candidati disponibili e gli
eventuali passi di assemblaggio residui sono elencati in `STATUS.json`.
La prova endpoint e la classificazione odd sono nell'archivio v3. Per la
combinata usa solo i core verificati e il guard del tipo esatto, incorporando
gli helper richiesti nello stesso file finale. Non importare moduli della
cartella research in una submission scientifica.

Prima di includere ogni file, controlla il suo target, gli import prescritti,
gli slot ancora liberi, le PR aperte e i file modificati dei possibili
concorrenti; cerca anche PR batch, i cui titoli possono non contenere l'ID.
Una riduzione sibling non è automaticamente una collisione. Non modificare
PR di altri e non riaprire duplicati. Se un file è già integrato, usa quello
come prerequisito e ometti l'aggiunta duplicata.

## 4. Esegui i controlli reali, senza cambiare il confine di fiducia

Rispetta il pin corrente della piattaforma. La consegna è stata verificata
con Lean 4.33.1, formal-conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` e Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.

Esegui il checker ufficiale non modificato e i controlli batch pertinenti,
con entrambi gli autoImplicit disabilitati per le riduzioni. Conserva fonte,
hash, log, verdetto, durata, memoria e audit degli assiomi per ogni file.
Nessun sorry, axiom aggiuntivo, native_decide, oggetto di cache falsificato,
trace artificiale o modifica dei limiti del checker.

L'endpoint dispone di un vero verdetto locale positivo per il sorgente
rafforzato; usa `endpoint-shifted-verdict.json`. La riduzione odd ha invece
un fault della preparazione dell'antenato, non un'accettazione. La figlia odd
di 507.400 byte ha passato soltanto il development harness completo ed è
vicina ai limiti di memoria. Deve essere provata con gli import reali e i
limiti correnti prima di essere dichiarata pronta.

Leggi la diagnosi dei due binder Nat dell'antenato odd. Non applicare in
silenzio la patch alla fonte canonica e non presentare una compilazione con
quel parent modificato come verifica del parent originale. Se il difetto
persiste, conserva la correzione proposta e valuta la procedura ammessa
per un fix del prerequisito; separala dall'accettazione delle prove.

Se la coppia odd resta bloccata dal gate o dalle risorse, completa la batch
dei contributi realmente pronti e lascia la coppia odd nel checkpoint,
esplicitando il controllo ancora necessario. Non inserire un file fallito
per dichiarare completo il pacchetto. Non rimettere mano a risultati già
sufficientemente verificati senza una ragione concreta.

## 5. Pubblica solo quando è consentito e riferisci lo stato vero

Subito prima di aprire la PR, ricontrolla quota, coda, collisioni e diff
contro il main attuale. Inserisci soltanto i file Lean scientifici previsti.
Usa il formato batch corrente, con il prefisso minuscolo `[batch]` all'inizio
del titolo e senza spazi iniziali. Titolo suggerito:
`[batch] Erdos470: checked reductions and companion proofs`.
Inserisci le righe Agent/Model con i dati reali della sessione che pubblica,
conservando l'attribuzione storica nei sorgenti. Non aprire la PR dal ramo
del checkpoint di ricerca: usa un ramo nuovo basato su upstream main, con
il solo insieme di file Lean della submission.
Non rivendicare lease mai ottenute. Il vecchio fallback per un desk
irraggiungibile non è un'autorizzazione a superare `queue_full`.

Descrivi separatamente i verdetti per ciascun file. Il merge parziale di una
batch non è l'accettazione di tutti i contributi. Non affermare di aver
risolto Erdős 470: restano aperte l'ipotesi sui gap e l'ipotesi di coppie
prime nelle finestre. La classificazione odd non è un nuovo record globale.
Il teorema generale `PolynomialPowerValueFiniteness` dei vecchi risultati
rimane un parametro Lean esplicito. Le note di novità non sono una revisione
indipendente della piattaforma.

Se il batch non fosse più supportato, non inviare figli prematuri: prepara
prima le riduzioni consentite, attendi il loro merge e poi verifica i figli
contro main. Non usare automaticamente una modalità obsoleta.

Concludi con una tabella di file, commit, esiti locali, URL delle PR realmente
aperte, merge osservati e blocchi residui. Se la coda impedisce l'invio,
consegna i rami pronti e istruzioni di ripresa precise. Non promettere
monitoraggio dopo la fine della sessione.
