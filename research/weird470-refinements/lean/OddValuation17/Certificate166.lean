import OddValuation17.Certificate165

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1328 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 151 D) D)) D)) D) (E (P (P (P (P D D) (E (J 159 D) D)) (E (J 163 D) D)) D) D)) (E (P (P (P (P (P D D) (E (J 165 D) D)) (E (J 169 D) D)) D) (E (J 179 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 167 D) D)) D) (E (J 175 D) D)) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 201 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 197 D) D)) D) (E (J 209 D) D)) (E (J 217 D) D)) D) (E (J 235 D) D)) (E (J 247 D) D)) D) (E (J 275 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 233 D) D)) D) (E (J 253 D) D)) (E (J 263 D) D)) D) (E (J 291 D) D)) (E (J 309 D) D)) D) (E (J 353 D) D)) D) D) D) (E (J 521 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1328 : (State.search 52925 68820 83 3).Closed :=
  checkCertificate_sound cert_chunk1328 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1329 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 159 D) D)) D)) D) (E (P (P (P (P D D) (E (J 169 D) D)) (E (J 175 D) D)) D) D)) (E (P (P (P (P (P D D) (E (J 175 D) D)) (E (J 181 D) D)) D) (E (J 193 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 177 D) D)) D) (E (J 189 D) D)) (E (J 195 D) D)) D) (E (J 209 D) D)) (E (J 219 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 213 D) D)) D) (E (J 227 D) D)) (E (J 237 D) D)) D) (E (J 259 D) D)) (E (J 273 D) D)) D) (E (J 307 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 257 D) D)) D) (E (J 279 D) D)) (E (J 293 D) D)) D) (E (J 327 D) D)) (E (J 349 D) D)) D) (E (J 407 D) D)) D) D) D) (E (J 651 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1329 : (State.search 51475 66960 83 3).Closed :=
  checkCertificate_sound cert_chunk1329 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1330 : Certificate := (P (P (P (P (S (State.search 725 930 79 4) chunk1327) D) D) (E (P (P (P (P (S (State.search 52925 68820 83 3) chunk1328) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 271 D) D)) D) (E (J 297 D) D)) (E (J 313 D) D)) D) (E (J 353 D) D)) (E (J 379 D) D)) D) (E (J 449 D) D)) D) D) D) (E (J 763 D) D)) D) D) (E (J 1965 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (S (State.search 51475 66960 83 3) chunk1329) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 303 D) D)) D) (E (J 337 D) D)) (E (J 357 D) D)) D) (E (J 409 D) D)) (E (J 443 D) D)) D) (E (J 541 D) D)) D) D) D) (E (J 1073 D) D)) D) D) (E (J 7817 D) D))) D)) D) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 441 D) D)) D) (E (J 513 D) D)) (E (J 563 D) D)) D) (E (J 707 D) D)) (E (J 815 D) D)) D) (E (J 1217 D) D)) D) D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1330 : (State.search 725 930 71 4).Closed :=
  checkCertificate_sound cert_chunk1330 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1331 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 185 D) D)) D)) D) (E (P (P (P (P (P D (E (J 185 D) D)) D) (E (J 197 D) D)) (E (J 205 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 193 D) D)) D) (E (J 205 D) D)) (E (J 213 D) D)) D) (E (J 229 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 209 D) D)) D) (E (J 223 D) D)) (E (J 233 D) D)) D) (E (J 253 D) D)) (E (J 267 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 257 D) D)) D) (E (J 281 D) D)) (E (J 295 D) D)) D) (E (J 331 D) D)) (E (J 353 D) D)) D) (E (J 411 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 325 D) D)) D) (E (J 363 D) D)) (E (J 387 D) D)) D) (E (J 451 D) D)) (E (J 493 D) D)) D) (E (J 617 D) D)) D) D) D) (E (J 1419 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1331 : (State.search 48575 63240 83 3).Closed :=
  checkCertificate_sound cert_chunk1331 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1332 : Certificate := (E (P (P (P (P (P (P (P (S (State.search 48575 63240 83 3) chunk1331) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 405 D) D)) D) (E (J 467 D) D)) (E (J 507 D) D)) D) (E (J 619 D) D)) (E (J 703 D) D)) D) (E (J 981 D) D)) D) D) D) (E (J 9805 D) D))) D)) D) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 415 D) D)) D) D) D) D) D) D) (E (J 695 D) D)) D) (E (J 895 D) D)) (E (J 1057 D) D)) D) (E (J 1705 D) D)) (E (J 2525 D) D)) D)) D)) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 493 D) D)) D) D) D) D) D) D) (E (J 945 D) D)) D) (E (J 1359 D) D)) (E (J 1769 D) D)) D) (E (J 4855 D) D)) (E (J 64413 D) D))) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1332 : (State.power 725 930 67 1 3).Closed :=
  checkCertificate_sound cert_chunk1332 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1333 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 223 D) D)) D) D)) (E (P (P (P (P D D) (E (J 233 D) D)) D) (E (J 251 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 253 D) D)) D) (E (J 277 D) D)) (E (J 289 D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 267 D) D)) D) (E (J 291 D) D)) (E (J 307 D) D)) D) (E (J 345 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 299 D) D)) D) (E (J 331 D) D)) (E (J 351 D) D)) D) (E (J 401 D) D)) (E (J 435 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 411 D) D)) D) (E (J 475 D) D)) (E (J 517 D) D)) D) (E (J 635 D) D)) (E (J 723 D) D)) D) (E (J 1021 D) D)) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1333 : (State.search 44225 57660 89 3).Closed :=
  checkCertificate_sound cert_chunk1333 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1334 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 44225 57660 89 3) chunk1333) D) D) (E (J 95 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 617 D) D)) D) (E (J 769 D) D)) (E (J 885 D) D)) D) (E (J 1297 D) D)) (E (J 1723 D) D)) D) (E (J 5683 D) D))) D)) D) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 503 D) D)) D) D) D) D) D) D) (E (J 981 D) D)) D) (E (J 1433 D) D)) (E (J 1895 D) D)) D) (E (J 5955 D) D))) D)) D) D) (E (J 113 (P (P (P (P (P (P (P (P (P D (E (J 833 D) D)) D) (E (J 1041 D) D)) D) D) D) D) D) D)) D)) (E (J 117 (P (P (P (P (P (P (P (P D D) (E (J 1223 D) D)) D) (E (J 1725 D) D)) D) D) D) D)) D)) D) (E (J 131 (P (P D D) D)) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1334 : (State.search 44225 57660 65 3).Closed :=
  checkCertificate_sound cert_chunk1334 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1335 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 255 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 267 D) D)) D) (E (J 291 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D D) D) D) (E (J 295 D) D)) D) (E (J 325 D) D)) (E (J 345 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 313 D) D)) D) (E (J 347 D) D)) (E (J 369 D) D)) D) (E (J 425 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 357 D) D)) D) (E (J 403 D) D)) (E (J 433 D) D)) D) (E (J 515 D) D)) (E (J 569 D) D)) D) D)) D) D) D) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 531 D) D)) D) (E (J 643 D) D)) (E (J 721 D) D)) D) (E (J 973 D) D)) (E (J 1195 D) D)) D) (E (J 2313 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1335 : (State.search 42775 55800 89 3).Closed :=
  checkCertificate_sound cert_chunk1335 _ (by decide +kernel)

end OddValuation17
