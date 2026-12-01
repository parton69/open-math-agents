import OddValuation17.Certificate054

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk440 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 275 D) D)) (E (J 277 D) D)) D) D) (E (J 283 D) D)) D) D) (E (J 291 D) D)) D) D) (E (J 299 D) D)) D) D) D) D) (E (J 315 D) D)) (E (J 317 D) D)) D) D) (E (J 329 D) D)) D) (E (J 337 D) D)) (E (J 341 D) D)) D) (E (J 351 D) D)) D) D) D) D) D) (E (J 385 D) D)) D) D) D) D) D) (E (J 433 D) D)) (E (J 443 D) D)) D) (E (J 465 D) D)) (E (J 477 D) D)) D) D) D) D) (E (J 551 D) D)) (E (J 571 D) D)) D) D) (E (J 643 D) D)) D) D) (E (J 741 D) D)) D) (E (J 831 D) D)) D) D) (E (J 1029 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk440 : (State.search 175375 232128 157 2).Closed :=
  checkCertificate_sound cert_chunk440 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk441 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 297 D) D)) D) D) D) D) (E (J 307 D) D)) (E (J 309 D) D)) D) (E (J 315 D) D)) D) D) (E (J 323 D) D)) (E (J 327 D) D)) D) D) (E (J 335 D) D)) D) D) (E (J 345 D) D)) D) D) (E (J 357 D) D)) D) D) D) D) (E (J 379 D) D)) (E (J 385 D) D)) D) D) (E (J 401 D) D)) D) (E (J 413 D) D)) (E (J 421 D) D)) D) (E (J 435 D) D)) D) D) D) D) D) (E (J 489 D) D)) D) D) D) D) D) (E (J 567 D) D)) (E (J 585 D) D)) D) (E (J 623 D) D)) (E (J 645 D) D)) D) D) D) D) (E (J 791 D) D)) (E (J 831 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk441 : (State.search 169625 224640 179 2).Closed :=
  checkCertificate_sound cert_chunk441 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk442 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 461 D) D)) D) D) D) (E (J 475 D) D)) D) D) (E (J 485 D) D)) D) (E (J 493 D) D)) (E (J 497 D) D)) D) D) D) D) (E (J 519 D) D)) D) D) (E (J 533 D) D)) D) D) D) D) D) D) (E (J 575 D) D)) D) (E (J 589 D) D)) (E (J 595 D) D)) D) (E (J 611 D) D)) D) D) D) D) D) D) (E (J 675 D) D)) D) D) D) D) (E (J 735 D) D)) (E (J 749 D) D)) D) (E (J 779 D) D)) D) D) (E (J 829 D) D)) (E (J 849 D) D)) D) D) (E (J 915 D) D)) D) D) (E (J 995 D) D)) D) D) (E (J 1097 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk442 : (State.search 152375 202176 251 2).Closed :=
  checkCertificate_sound cert_chunk442 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk443 : Certificate := (P (P (P (P (P (P (P (S (State.search 2875 3744 67 3) chunk439) D) D) (E (J 135 (P (P (P (P (P (P (P (P (P (P (S (State.search 175375 232128 157 2) chunk440) D) D) (E (J 1391 D) D)) (E (J 1585 D) D)) D) D) D) D) (E (J 6613 D) D)) (E (J 21315 D) D))) (E (J 141 D) D))) (E (J 147 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 169625 224640 179 2) chunk441) D) D) (E (J 991 D) D)) D) D) (E (J 1245 D) D)) D) (E (J 1521 D) D)) D) D) (E (J 2359 D) D)) D) D) (E (J 5801 D) D)) (E (J 11891 D) D))) (E (J 153 D) D))) D) D) (E (J 203 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 152375 202176 251 2) chunk442) D) D) D) D) (E (J 1337 D) D)) (E (J 1403 D) D)) D) D) (E (J 1651 D) D)) D) (E (J 1883 D) D)) (E (J 2031 D) D)) D) (E (J 2417 D) D)) D) D) D) D) D) (E (J 6253 D) D)) D) D) D)) (E (J 219 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk443 : (State.search 2875 3744 53 3).Closed :=
  checkCertificate_sound cert_chunk443 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk444 : Certificate := (E (J 41 (P (P (P (P (P (S (State.search 2875 3744 53 3) chunk443) D) D) (E (J 395 D) (E (J 479 D) D))) D) (E (J 1691 D) (E (J 16057 D) D)))) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 443 D) D)) D)) D) (E (P (P (P (P D D) (E (J 539 D) D)) (E (J 601 D) D)) D) D)) D) D) D) (E (J 93 (P (P (P (P (P (P (P D (E (J 771 D) D)) D) (E (J 1069 D) D)) (E (J 1343 D) D)) D) (E (J 2937 D) D)) D)) D)) D) D) (E (J 101 (P (P (P (P D (E (J 1511 D) D)) (E (J 2033 D) D)) D) (E (J 7567 D) D))) D)) D) (E (J 107 (P (P D D) (E (J 16955 D) D))) D)) D) D) (E (J 121 D) D)) (E (J 127 D) D)) D) (E (J 143 D) D)) D) D) (E (J 179 D) D)) (E (J 199 D) D)) D) D) (E (J 323 D) D)) D) D) (E (J 1393 D) D))) (E (J 45 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk444 : (State.power 125 156 23 1 3).Closed :=
  checkCertificate_sound cert_chunk444 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk445 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 209 D) D)) D)) D) (E (P (P (P (P (P (P D D) D) D) (E (J 213 D) D)) (E (J 217 D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 217 D) D)) (E (J 219 D) D)) D) (E (J 223 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 217 D) D)) D) D) D) D) D) (E (J 231 D) D)) (E (J 233 D) D)) D) (E (J 239 D) D)) (E (J 243 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 219 D) D)) D) D) D) D) D) (E (J 235 D) D)) (E (J 237 D) D)) D) (E (J 243 D) D)) (E (J 247 D) D)) D) D) D) D) (E (J 265 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk445 : (State.search 2375 3120 179 3).Closed :=
  checkCertificate_sound cert_chunk445 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk446 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 2375 3120 179 3) chunk445) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 229 D) D)) D) D) D) D) D) (E (J 245 D) D)) (E (J 249 D) D)) D) (E (J 255 D) D)) (E (J 259 D) D)) D) D) D) D) (E (J 279 D) D)) (E (J 285 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 227 D) D)) D) D) D) D) D) (E (J 241 D) D)) D) D) D) D) D) (E (J 259 D) D)) (E (J 261 D) D)) D) (E (J 269 D) D)) (E (J 273 D) D)) D) D) D) D) (E (J 297 D) D)) (E (J 303 D) D)) D) D) (E (J 321 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 231 D) D)) D) (E (J 235 D) D)) D) D) D) D) D) (E (J 249 D) D)) D) D) D) D) D) (E (J 269 D) D)) (E (J 273 D) D)) D) (E (J 281 D) D)) (E (J 285 D) D)) D) D) D) D) (E (J 309 D) D)) (E (J 317 D) D)) D) D) (E (J 337 D) D)) D) D) (E (J 361 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk446 : (State.search 2375 3120 163 3).Closed :=
  checkCertificate_sound cert_chunk446 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk447 : Certificate := (P (P (P (P (P (P (S (State.search 2375 3120 163 3) chunk446) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 237 D) D)) D) (E (J 241 D) D)) (E (J 243 D) D)) D) (E (J 249 D) D)) D) D) D) D) D) (E (J 265 D) D)) D) D) D) D) D) (E (J 287 D) D)) (E (J 291 D) D)) D) (E (J 299 D) D)) (E (J 305 D) D)) D) D) D) D) (E (J 335 D) D)) (E (J 341 D) D)) D) D) (E (J 365 D) D)) D) D) (E (J 395 D) D)) D) (E (J 419 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 243 D) D)) (E (J 245 D) D)) D) D) (E (J 251 D) D)) D) (E (J 257 D) D)) (E (J 259 D) D)) D) (E (J 265 D) D)) D) D) D) D) D) (E (J 283 D) D)) D) D) D) D) D) (E (J 309 D) D)) (E (J 313 D) D)) D) (E (J 325 D) D)) (E (J 331 D) D)) D) D) D) D) (E (J 365 D) D)) (E (J 373 D) D)) D) D) (E (J 403 D) D)) D) D) (E (J 439 D) D)) D) (E (J 469 D) D)) D) D) (E (J 527 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk447 : (State.search 2375 3120 151 3).Closed :=
  checkCertificate_sound cert_chunk447 _ (by decide +kernel)

end OddValuation17
