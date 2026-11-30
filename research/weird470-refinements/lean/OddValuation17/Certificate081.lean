import OddValuation17.Certificate080

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk648 : Certificate := (P (P (P (P (P (S (State.search 1547 2016 83 3) chunk647) D) (E (J 95 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 195 D) D)) (E (J 197 D) D)) D) D) D) D) (E (J 209 D) D)) (E (J 211 D) D)) D) D) (E (J 219 D) D)) D) D) (E (J 231 D) D)) D) (E (J 239 D) D)) D) D) (E (J 253 D) D)) D) D) (E (J 269 D) D)) (E (J 277 D) D)) D) D) D) D) (E (J 319 D) D)) (E (J 329 D) D)) D) D) (E (J 369 D) D)) D) (E (J 405 D) D)) D) D) D) D) D) D) (E (J 669 D) D)) D) (E (J 851 D) D)) (E (J 997 D) D)) D) (E (J 1553 D) D)) (E (J 2205 D) D)) D) (E (J 20399 D) D))) (E (J 97 D) D))) D) D) (E (J 107 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 219 D) D)) D) D) D) D) D) (E (J 233 D) D)) (E (J 237 D) D)) D) (E (J 243 D) D)) (E (J 247 D) D)) D) D) D) D) (E (J 265 D) D)) (E (J 269 D) D)) D) D) (E (J 283 (P D D)) D)) D) D) (E (J 301 D) D)) D) (E (J 315 D) D)) D) D) (E (J 341 D) D)) D) D) (E (J 373 D) D)) (E (J 385 D) D)) D) D) D) D) (E (J 473 D) D)) (E (J 499 D) D)) D) D) (E (J 597 D) D)) D) (E (J 697 D) D)) D) D) D) D) D) D) (E (J 2137 D) D)) D) (E (J 6841 D) D))) (E (J 109 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk648 : (State.search 1547 2016 73 3).Closed :=
  checkCertificate_sound cert_chunk648 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk649 : Certificate := (P (P (S (State.search 1547 2016 73 3) chunk648) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 225 D) D)) D) D) D) D) D) (E (J 239 D) D)) D) D) D) D) D) (E (J 257 D) D)) (E (J 261 D) D)) D) (E (J 267 D) D)) (E (J 271 D) D)) D) D) D) D) (E (J 295 D) D)) (E (J 301 D) D)) D) D) (E (J 319 D) D)) D) D) (E (J 341 D) D)) D) (E (J 359 D) D)) D) D) (E (J 391 D) D)) D) D) (E (J 435 D) D)) (E (J 453 D) D)) D) D) D) D) (E (J 577 D) D)) (E (J 615 D) D)) D) D) (E (J 773 D) D)) D) (E (J 947 D) D)) D) D) D) D) D) D) (E (J 11437 D) D))) (E (J 113 D) D))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk649 : (State.search 1547 2016 69 3).Closed :=
  checkCertificate_sound cert_chunk649 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk650 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 255 D) D)) (E (J 257 D) D)) D) D) (E (J 263 D) D)) D) (E (J 269 D) D)) (E (J 271 D) D)) D) (E (J 277 D) D)) D) D) D) D) D) (E (J 299 D) D)) D) D) D) D) D) (E (J 327 D) D)) (E (J 333 D) D)) D) (E (J 345 D) D)) (E (J 351 D) D)) D) D) D) D) (E (J 391 D) D)) (E (J 399 D) D)) D) D) (E (J 433 D) D)) D) D) (E (J 475 D) D)) D) (E (J 511 D) D)) D) D) (E (J 581 D) D)) D) D) (E (J 681 D) D)) (E (J 725 D) D)) D) D) D) D) (E (J 1109 D) D)) (E (J 1255 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk650 : (State.search 103649 137088 133 2).Closed :=
  checkCertificate_sound cert_chunk650 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk651 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 311 D) D)) D) D) D) D) (E (J 323 D) D)) (E (J 325 D) D)) D) (E (J 331 D) D)) D) D) (E (J 339 D) D)) (E (J 343 D) D)) D) D) (E (J 353 D) D)) D) D) (E (J 365 D) D)) D) D) (E (J 377 D) D)) D) D) D) D) (E (J 403 D) D)) (E (J 407 D) D)) D) D) (E (J 427 D) D)) D) (E (J 441 D) D)) (E (J 449 D) D)) D) (E (J 465 D) D)) D) D) D) D) D) (E (J 527 D) D)) D) D) D) D) D) (E (J 621 D) D)) (E (J 641 D) D)) D) (E (J 687 D) D)) (E (J 713 D) D)) D) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk651 : (State.search 94367 124992 183 2).Closed :=
  checkCertificate_sound cert_chunk651 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk652 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 341 D) D)) D) (E (J 345 D) D)) (E (J 349 D) D)) D) (E (J 353 D) D)) D) D) D) D) D) D) (E (J 375 D) D)) D) D) D) D) (E (J 391 D) D)) (E (J 395 D) D)) D) (E (J 403 D) D)) D) D) (E (J 417 D) D)) (E (J 423 D) D)) D) D) (E (J 437 D) D)) D) D) (E (J 455 D) D)) D) D) (E (J 475 D) D)) D) D) D) D) (E (J 515 D) D)) (E (J 525 D) D)) D) D) (E (J 557 D) D)) D) (E (J 581 D) D)) (E (J 595 D) D)) D) (E (J 623 D) D)) D) D) D) D) D) (E (J 741 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk652 : (State.search 91273 120960 209 2).Closed :=
  checkCertificate_sound cert_chunk652 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk653 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 507 D) D)) D) D) (E (J 515 D) D)) D) (E (J 521 D) D)) D) D) (E (J 529 D) D)) (E (J 533 D) D)) D) D) D) D) (E (J 549 D) D)) (E (J 553 D) D)) D) D) D) D) (E (J 571 D) D)) D) D) D) (E (J 587 D) D)) D) (E (J 595 D) D)) D) D) D) (E (J 615 D) D)) D) D) (E (J 631 D) D)) D) (E (J 641 D) D)) D) D) (E (J 659 D) D)) D) D) (E (J 679 D) D)) D) D) D) (E (J 709 D) D)) D) D) (E (J 733 D) D)) D) (E (J 751 D) D)) (E (J 761 D) D)) D) D) D) D) (E (J 813 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk653 : (State.search 81991 108864 335 2).Closed :=
  checkCertificate_sound cert_chunk653 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk654 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 1547 2016 69 3) chunk649) (E (J 123 (P (P (P (P (S (State.search 103649 137088 133 2) chunk650) (E (J 2151 D) D)) D) (E (J 4423 D) D)) D)) (E (J 125 D) D))) D) D) (E (J 149 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 94367 124992 183 2) chunk651) (E (J 897 D) D)) (E (J 949 D) D)) D) D) (E (J 1163 D) D)) D) D) (E (J 1529 D) D)) D) (E (J 1969 D) D)) D) D) (E (J 3641 D) D)) D) D) (E (J 43295 D) D))) (E (J 155 D) D))) (E (J 163 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 91273 120960 209 2) chunk652) D) D) D) D) (E (J 939 D) D)) (E (J 985 D) D)) D) (E (J 1099 D) D)) (E (J 1169 D) D)) D) D) D) D) (E (J 1761 D) D)) (E (J 1975 D) D)) D) D) (E (J 3189 D) D)) D) D) (E (J 9343 D) D)) D)) (E (J 171 D) D))) D) D) (E (J 237 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 81991 108864 335 2) chunk653) D) (E (J 851 D) D)) D) D) D) D) D) D) (E (J 959 D) D)) D) (E (J 997 D) D)) (E (J 1017 D) D)) D) (E (J 1063 D) D)) D) D) D) D) D) D) (E (J 1273 D) D)) D) D) D) D) (E (J 1503 D) D)) (E (J 1563 D) D)) D) (E (J 1699 D) D)) D) D) (E (J 1965 D) D)) (E (J 2075 D) D)) D) D) (E (J 2517 D) D)) D) D) (E (J 3239 D) D)) D) D) (E (J 4629 D) D)) D) D) D) D) (E (J 19463 D) D)) (E (J 59533 D) D))) (E (J 259 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk654 : (State.search 1547 2016 53 3).Closed :=
  checkCertificate_sound cert_chunk654 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk655 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (J 239 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 311 D) D)) D) (E (J 337 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 311 D) D)) D) D) (E (J 347 D) D)) D) (E (J 377 D) D)) D) D) D) D) D) D) (E (J 595 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 327 D) D)) D) D) (E (J 367 D) D)) D) (E (J 403 D) D)) D) D) D) D) D) D) (E (J 663 D) D)) D) (E (J 843 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 357 D) D)) (E (J 371 D) D)) D) D) (E (J 425 D) D)) D) (E (J 471 D) D)) D) D) D) D) D) D) (E (J 869 D) D)) D) (E (J 1209 D) D)) (E (J 1521 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk655 : (State.search 26299 34384 103 3).Closed :=
  checkCertificate_sound cert_chunk655 _ (by decide +kernel)

end OddValuation17
