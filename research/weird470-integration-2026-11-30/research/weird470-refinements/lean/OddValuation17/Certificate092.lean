import OddValuation17.Certificate091

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk736 : Certificate := (P (P (P (P (P (P (S (State.search 1463 1920 151 3) chunk735) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 225 D) D)) D) D) D) D) D) (E (J 241 D) D)) (E (J 243 D) D)) D) (E (J 251 D) D)) (E (J 253 D) D)) D) D) D) D) (E (J 273 D) D)) (E (J 279 D) D)) D) D) (E (J 295 D) D)) D) D) (E (J 313 D) D)) D) (E (J 329 D) D)) D) D) (E (J 355 D) D)) D) D) (E (J 391 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 231 D) D)) (E (J 233 D) D)) D) (E (J 237 D) D)) D) D) D) D) D) (E (J 253 D) D)) D) D) D) D) D) (E (J 273 D) D)) (E (J 277 D) D)) D) (E (J 285 D) D)) (E (J 289 D) D)) D) D) D) D) (E (J 315 D) D)) (E (J 321 D) D)) D) D) (E (J 343 D) D)) D) D) (E (J 369 D) D)) D) (E (J 389 D) D)) D) D) (E (J 429 D) D)) D) D) (E (J 481 D) D)) (E (J 503 D) D)) D) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk736 : (State.search 1463 1920 139 3).Closed :=
  checkCertificate_sound cert_chunk736 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk737 : Certificate := (P (P (P (P (S (State.search 1463 1920 139 3) chunk736) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 237 D) D)) (E (J 239 D) D)) D) (E (J 243 D) D)) D) D) D) D) D) (E (J 259 D) D)) D) D) D) D) D) (E (J 281 D) D)) (E (J 285 D) D)) D) (E (J 293 D) D)) (E (J 297 D) D)) D) D) D) D) (E (J 325 D) D)) (E (J 333 D) D)) D) D) (E (J 355 D) D)) D) D) (E (J 383 D) D)) D) (E (J 407 D) D)) D) D) (E (J 449 D) D)) D) D) (E (J 507 D) D)) (E (J 531 D) D)) D) D) D) D) (E (J 711 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 243 D) D)) (E (J 245 D) D)) D) D) (E (J 253 D) D)) D) (E (J 257 D) D)) (E (J 259 D) D)) D) (E (J 265 D) D)) D) D) D) D) D) (E (J 285 D) D)) D) D) D) D) D) (E (J 309 D) D)) (E (J 315 D) D)) D) (E (J 325 D) D)) (E (J 331 D) D)) D) D) D) D) (E (J 365 D) D)) (E (J 373 D) D)) D) D) (E (J 403 D) D)) D) D) (E (J 439 D) D)) D) (E (J 471 D) D)) D) D) (E (J 527 D) D)) D) D) (E (J 609 D) D)) (E (J 643 D) D)) D) D) D) D) (E (J 931 D) D)) (E (J 1031 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk737 : (State.search 1463 1920 131 3).Closed :=
  checkCertificate_sound cert_chunk737 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk738 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 259 D) D)) (E (J 261 D) D)) D) D) (E (J 269 D) D)) D) (E (J 273 D) D)) (E (J 277 D) D)) D) (E (J 283 D) D)) D) D) D) D) D) (E (J 305 D) D)) D) D) D) D) D) (E (J 333 D) D)) (E (J 339 D) D)) D) (E (J 353 D) D)) (E (J 359 D) D)) D) D) D) D) (E (J 401 D) D)) (E (J 411 D) D)) D) D) (E (J 447 D) D)) D) D) (E (J 491 D) D)) D) (E (J 529 D) D)) D) D) (E (J 605 D) D)) D) D) (E (J 713 D) D)) (E (J 761 D) D)) D) D) D) D) (E (J 1199 D) D)) (E (J 1369 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk738 : (State.search 185801 245760 135 2).Closed :=
  checkCertificate_sound cert_chunk738 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk739 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 285 D) D)) (E (J 287 D) D)) D) (E (J 291 D) D)) D) D) (E (J 297 D) D)) (E (J 301 D) D)) D) D) (E (J 309 D) D)) D) D) (E (J 317 D) D)) D) D) (E (J 327 D) D)) D) D) D) D) (E (J 345 D) D)) (E (J 349 D) D)) D) D) (E (J 363 D) D)) D) (E (J 373 D) D)) (E (J 379 D) D)) D) (E (J 389 D) D)) D) D) D) D) D) (E (J 433 D) D)) D) D) D) D) D) (E (J 493 D) D)) (E (J 507 D) D)) D) (E (J 535 D) D)) (E (J 551 D) D)) D) D) D) D) (E (J 655 D) D)) (E (J 683 D) D)) D) D) (E (J 785 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk739 : (State.search 165319 218880 171 2).Closed :=
  checkCertificate_sound cert_chunk739 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk740 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 301 D) D)) D) D) D) D) (E (J 313 D) D)) (E (J 315 D) D)) D) (E (J 321 D) D)) D) D) (E (J 329 D) D)) (E (J 333 D) D)) D) D) (E (J 343 D) D)) D) D) (E (J 353 D) D)) D) D) (E (J 365 D) D)) D) D) D) D) (E (J 389 D) D)) (E (J 393 D) D)) D) D) (E (J 411 D) D)) D) (E (J 423 D) D)) (E (J 431 D) D)) D) (E (J 447 D) D)) D) D) D) D) D) (E (J 503 D) D)) D) D) D) D) D) (E (J 587 D) D)) (E (J 605 D) D)) D) (E (J 647 D) D)) (E (J 669 D) D)) D) D) D) D) (E (J 831 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk740 : (State.search 159467 211200 181 2).Closed :=
  checkCertificate_sound cert_chunk740 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk741 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 319 D) D)) D) D) D) D) (E (J 331 D) D)) (E (J 333 D) D)) D) (E (J 339 D) D)) D) D) (E (J 349 D) D)) (E (J 353 D) D)) D) D) (E (J 363 D) D)) D) D) (E (J 375 D) D)) D) D) (E (J 389 D) D)) D) D) D) D) (E (J 415 D) D)) (E (J 421 D) D)) D) D) (E (J 441 D) D)) D) (E (J 457 D) D)) (E (J 465 D) D)) D) (E (J 483 D) D)) D) D) D) D) D) (E (J 551 D) D)) D) D) D) D) D) (E (J 653 D) D)) (E (J 675 D) D)) D) (E (J 727 D) D)) (E (J 757 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk741 : (State.search 156541 207360 187 2).Closed :=
  checkCertificate_sound cert_chunk741 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk742 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 1463 1920 131 3) chunk737) D) (E (P (P (P (S (State.search 185801 245760 135 2) chunk738) D) (E (J 2511 D) D)) D) D)) D) D) D) D) D) D) (E (J 141 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 165319 218880 171 2) chunk739) D) (E (J 939 D) D)) D) (E (J 1087 D) D)) D) D) (E (J 1457 D) D)) D) D) (E (J 2299 D) D)) (E (J 2887 D) D)) D) D) D)) D)) D) (E (J 147 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 159467 211200 181 2) chunk740) (E (J 875 D) D)) D) D) (E (J 1053 D) D)) D) D) (E (J 1345 D) D)) D) (E (J 1673 D) D)) D) D) (E (J 2745 D) D)) D) D) (E (J 8861 D) D)) (E (J 40741 D) D))) D)) (E (J 151 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 156541 207360 187 2) chunk741) D) D) (E (J 967 D) D)) (E (J 1027 D) D)) D) D) (E (J 1281 D) D)) D) D) (E (J 1743 D) D)) D) (E (J 2339 D) D)) D) D) (E (J 5143 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk742 : (State.search 1463 1920 107 3).Closed :=
  checkCertificate_sound cert_chunk742 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk743 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 329 D) D)) D) (E (J 333 D) D)) (E (J 335 D) D)) D) (E (J 341 D) D)) D) D) D) D) D) D) (E (J 359 D) D)) D) D) D) D) (E (J 375 D) D)) (E (J 379 D) D)) D) (E (J 387 D) D)) D) D) (E (J 399 D) D)) (E (J 403 D) D)) D) D) (E (J 419 D) D)) D) D) (E (J 435 D) D)) D) D) (E (J 453 D) D)) D) D) D) D) (E (J 489 D) D)) (E (J 497 D) D)) D) D) (E (J 525 D) D)) D) (E (J 547 D) D)) (E (J 559 D) D)) D) (E (J 585 D) D)) D) D) D) D) D) (E (J 687 D) D)) D) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk743 : (State.search 150689 199680 203 2).Closed :=
  checkCertificate_sound cert_chunk743 _ (by decide +kernel)

end OddValuation17
