import OddValuation17.Certificate122

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk984 : Certificate := (P (P (P (P (S (State.search 3335 4320 79 3) chunk983) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 133 D) D)) D) D) D) D) D) D) (E (J 153 D) D)) D) (E (J 161 D) D)) (E (J 167 D) D)) D) (E (J 177 D) D)) (E (J 183 D) D)) D) (E (J 199 D) D)) D) D) D) (E (J 243 D) D)) D) D) (E (J 301 D) D)) D) (E (J 367 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 137 D) D)) D) (E (J 141 D) D)) D) D) D) D) D) D) (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 177 D) D)) D) (E (J 189 D) D)) (E (J 197 D) D)) D) (E (J 215 D) D)) D) D) D) (E (J 267 D) D)) D) D) (E (J 339 D) D)) D) (E (J 427 D) D)) D) D) (E (J 765 D) (E (J 891 D) D))) (E (P (P D D) (E (J 899 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk984 : (State.search 3335 4320 71 3).Closed :=
  checkCertificate_sound cert_chunk984 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk985 : Certificate := (P (P (P (P (P (S (State.search 3335 4320 71 3) chunk984) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 145 D) D)) (E (J 147 D) D)) D) D) (E (J 153 D) D)) D) (E (J 159 D) D)) D) D) D) D) D) D) (E (J 189 D) D)) D) (E (J 201 D) D)) (E (J 209 D) D)) D) (E (J 225 D) D)) (E (J 235 D) D)) D) (E (J 261 D) D)) D) D) D) (E (J 343 D) D)) D) D) (E (J 473 D) D)) D) (E (J 663 D) D)) D) D) (E (J 2089 D) (E (J 3407 D) D))) (E (J 10201 D) D))) (E (J 71 (P (P (P D D) D) (E (J 3859 D) D))) D))) D) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 159 D) D)) D) D) (E (J 165 D) D)) (E (J 167 D) D)) D) D) D) D) (E (J 183 D) D)) (E (J 185 D) D)) D) D) (E (J 199 D) D)) D) (E (J 209 D) D)) D) D) D) D) D) D) (E (J 261 D) D)) D) (E (J 285 D) D)) (E (J 299 D) D)) D) (E (J 335 D) D)) (E (J 359 D) D)) D) (E (J 419 D) D)) D) D) D) (E (J 681 D) D)) D) D) (E (J 1509 D) D)) D) (E (J 16651 D) D))) (E (J 79 (P (P D (E (J 2511 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk985 : (State.search 3335 4320 61 3).Closed :=
  checkCertificate_sound cert_chunk985 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk986 : Certificate := (P (P (P (P (S (State.search 3335 4320 61 3) chunk985) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 167 D) D)) D) D) (E (J 173 D) D)) D) D) (E (J 181 D) D)) (E (J 185 D) D)) D) D) D) D) (E (J 203 D) D)) (E (J 207 D) D)) D) D) (E (J 223 D) D)) D) (E (J 235 D) D)) D) D) D) D) D) D) (E (J 305 D) D)) D) (E (J 337 D) D)) (E (J 357 D) D)) D) (E (J 411 D) D)) (E (J 445 D) D)) D) (E (J 545 D) D)) D) D) D) (E (J 1087 D) D)) D) D) (E (J 8617 D) D))) (E (J 83 (P D D)) D))) D) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 197 D) D)) (E (J 201 D) D)) D) D) D) D) (E (J 213 D) D)) (E (J 215 D) D)) D) D) (E (J 225 D) D)) D) D) (E (J 235 D) D)) D) (E (J 243 D) D)) D) D) (E (J 259 D) D)) D) D) (E (J 277 D) D)) (E (J 283 D) D)) D) D) D) D) (E (J 329 D) D)) (E (J 341 D) D)) D) D) (E (J 383 D) D)) D) (E (J 423 D) D)) D) D) D) D) D) D) (E (J 715 D) D)) D) (E (J 929 D) D)) (E (J 1105 D) D)) D) (E (J 1833 D) D)) (E (J 2817 D) D)) D)) (E (J 99 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk986 : (State.search 3335 4320 53 3).Closed :=
  checkCertificate_sound cert_chunk986 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk987 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 257 D) D)) D) D) D) D) (E (J 269 D) D)) (E (J 271 D) D)) D) D) (E (J 281 D) D)) D) (E (J 287 D) D)) (E (J 289 D) D)) D) (E (J 297 D) D)) D) D) D) D) D) (E (J 321 D) D)) D) D) D) D) D) (E (J 353 D) D)) (E (J 359 D) D)) D) (E (J 373 D) D)) (E (J 381 D) D)) D) D) D) D) (E (J 427 D) D)) (E (J 439 D) D)) D) D) (E (J 479 D) D)) D) D) (E (J 533 D) D)) D) (E (J 577 D) D)) D) D) (E (J 667 D) D)) D) D) (E (J 803 D) D)) (E (J 863 D) D)) D) D) D) D) (E (J 1475 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk987 : (State.search 156745 207360 139 2).Closed :=
  checkCertificate_sound cert_chunk987 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk988 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 339 D) D)) D) D) (E (J 345 D) D)) D) D) D) D) D) D) (E (J 361 D) D)) D) (E (J 367 D) D)) (E (J 369 D) D)) D) (E (J 375 D) D)) D) D) D) D) D) D) (E (J 399 D) D)) D) D) D) D) (E (J 419 D) D)) (E (J 423 D) D)) D) (E (J 433 D) D)) D) D) (E (J 449 D) D)) (E (J 455 D) D)) D) D) (E (J 473 D) D)) D) D) (E (J 493 D) D)) D) D) (E (J 517 D) D)) D) D) D) D) (E (J 565 D) D)) (E (J 577 D) D)) D) D) (E (J 615 D) D)) D) (E (J 643 D) D)) (E (J 659 D) D)) D) (E (J 697 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk988 : (State.search 143405 190080 223 2).Closed :=
  checkCertificate_sound cert_chunk988 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk989 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 461 D) D)) D) D) (E (J 471 D) D)) D) D) (E (J 481 D) D)) D) D) D) (E (J 495 D) D)) D) D) (E (J 507 D) D)) D) (E (J 515 D) D)) (E (J 519 D) D)) D) D) D) D) (E (J 543 D) D)) D) D) (E (J 559 D) D)) D) D) D) D) D) D) (E (J 605 D) D)) D) (E (J 619 D) D)) (E (J 627 D) D)) D) (E (J 645 D) D)) D) D) D) D) D) D) (E (J 717 D) D)) D) D) D) D) (E (J 785 D) D)) (E (J 799 D) D)) D) (E (J 835 D) D)) D) D) (E (J 893 D) D)) (E (J 915 D) D)) D) D) (E (J 993 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk989 : (State.search 136735 181440 263 2).Closed :=
  checkCertificate_sound cert_chunk989 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk990 : Certificate := (P (P (P (P (P (P (S (State.search 3335 4320 53 3) chunk986) D) D) (E (J 125 (P (P (P (P (P (P (S (State.search 156745 207360 139 2) chunk987) (E (J 1745 D) D)) D) D) (E (J 4143 D) D)) D) (E (J 360925 D) D))) (E (J 133 D) D))) D) (E (J 167 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 143405 190080 223 2) chunk988) D) D) D) D) D) (E (J 845 D) D)) D) D) D) D) D) (E (J 1113 D) D)) (E (J 1181 D) D)) D) (E (J 1347 D) D)) (E (J 1453 D) D)) D) D) D) D) (E (J 2499 D) D)) (E (J 2951 D) D)) D) D) (E (J 6843 D) D)) D) D)) (E (J 185 D) D))) (E (J 207 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 136735 181440 263 2) chunk989) D) D) (E (J 1089 D) D)) D) D) (E (J 1211 D) D)) D) D) D) D) (E (J 1513 D) D)) (E (J 1595 D) D)) D) D) (E (J 1925 D) D)) D) (E (J 2249 D) D)) (E (J 2461 D) D)) D) (E (J 3053 D) D)) D) D) D) D) D) (E (J 13575 D) D)) D)) (E (J 235 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk990 : (State.search 3335 4320 41 3).Closed :=
  checkCertificate_sound cert_chunk990 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk991 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 181 D) D)) D) D) D) (E (J 217 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 203 D) D)) D) D) D) (E (J 249 D) D)) D) D) (E (J 313 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 233 D) D)) D) (E (J 257 D) D)) D) D) D) (E (J 337 D) D)) D) D) (E (J 461 D) D)) D) (E (J 639 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 255 D) D)) D) (E (J 285 D) D)) D) D) D) (E (J 385 D) D)) D) D) (E (J 559 D) D)) D) (E (J 843 D) D)) D) D) (E (J 6301 D) D)) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk991 : (State.search 96715 125424 69 3).Closed :=
  checkCertificate_sound cert_chunk991 _ (by decide +kernel)

end OddValuation17
