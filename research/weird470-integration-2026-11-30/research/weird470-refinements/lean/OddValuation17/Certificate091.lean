import OddValuation17.Certificate090

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk728 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 263 D) D)) D) D) D) D) (E (J 275 D) D)) (E (J 277 D) D)) D) D) (E (J 287 D) D)) D) (E (J 293 D) D)) (E (J 295 D) D)) D) (E (J 303 D) D)) D) D) D) D) D) (E (J 327 D) D)) D) D) D) D) D) (E (J 361 D) D)) (E (J 369 D) D)) D) (E (J 383 D) D)) (E (J 391 D) D)) D) D) D) D) (E (J 441 D) D)) (E (J 453 D) D)) D) D) (E (J 497 D) D)) D) D) (E (J 555 D) D)) D) (E (J 603 D) D)) D) D) (E (J 703 D) D)) D) D) (E (J 853 D) D)) (E (J 923 D) D)) D) D) D) D) (E (J 1655 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk728 : (State.search 104489 138240 139 2).Closed :=
  checkCertificate_sound cert_chunk728 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk729 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 341 D) D)) D) D) (E (J 347 D) D)) D) D) D) D) D) D) (E (J 365 D) D)) D) (E (J 371 D) D)) (E (J 373 D) D)) D) (E (J 379 D) D)) D) D) D) D) D) D) (E (J 403 D) D)) D) D) D) D) (E (J 423 D) D)) (E (J 427 D) D)) D) (E (J 437 D) D)) D) D) (E (J 453 D) D)) (E (J 459 D) D)) D) D) (E (J 477 D) D)) D) D) (E (J 499 D) D)) D) D) (E (J 523 D) D)) D) D) D) D) (E (J 571 D) D)) (E (J 583 D) D)) D) D) (E (J 623 D) D)) D) (E (J 653 D) D)) (E (J 669 D) D)) D) (E (J 707 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk729 : (State.search 93863 124416 223 2).Closed :=
  checkCertificate_sound cert_chunk729 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk730 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 767 D) D)) D) D) (E (J 785 D) D)) D) (E (J 799 D) D)) D) D) (E (J 819 D) D)) (E (J 827 D) D)) D) D) D) D) (E (J 867 D) D)) (E (J 875 D) D)) D) D) D) D) (E (J 921 D) D)) D) D) D) (E (J 965 D) D)) D) (E (J 989 D) D)) D) D) D) (E (J 1043 D) D)) D) D) (E (J 1087 D) D)) D) (E (J 1121 D) D)) D) D) (E (J 1177 D) D)) D) D) (E (J 1241 D) D)) D) D) D) (E (J 1343 D) D)) D) D) (E (J 1433 D) D)) D) (E (J 1503 D) D)) (E (J 1541 D) D)) D) D) D) D) (E (J 1775 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk730 : (State.search 83237 110592 333 2).Closed :=
  checkCertificate_sound cert_chunk730 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk731 : Certificate := (P (P (P (P (P (P (P (P (P (P (S (State.search 1771 2304 67 3) chunk726) D) D) (E (J 119 (P (P (P (S (State.search 108031 142848 127 2) chunk727) D) D) D)) (E (J 123 D) D))) (E (J 127 (P (P (P (P (P (S (State.search 104489 138240 139 2) chunk728) (E (J 2001 D) D)) D) D) (E (J 5953 D) D)) D)) (E (J 133 D) D))) D) D) (E (J 169 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 93863 124416 223 2) chunk729) D) D) D) D) D) (E (J 861 D) D)) D) D) D) D) D) (E (J 1143 D) D)) (E (J 1213 D) D)) D) (E (J 1389 D) D)) (E (J 1501 D) D)) D) D) D) D) (E (J 2645 D) D)) (E (J 3159 D) D)) D) D) (E (J 8073 D) D)) D)) (E (J 179 D) D))) D) D) (E (J 283 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 83237 110592 333 2) chunk730) (E (J 1961 D) D)) D) D) D) D) D) D) (E (J 2655 D) D)) D) (E (J 2971 D) D)) (E (J 3163 D) D)) D) (E (J 3645 D) D)) D) D) D) D) D) D) (E (J 8393 D) D)) D) D) D) D)) (E (J 323 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk731 : (State.search 1771 2304 47 3).Closed :=
  checkCertificate_sound cert_chunk731 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk732 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D D) D) D) (E (J 207 D) D)) D) D)) (E (P (P (P (P (P (P D D) D) D) (E (J 215 D) D)) D) (E (J 231 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 233 D) D)) D) (E (J 251 D) D)) (E (J 263 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 243 D) D)) D) (E (J 263 D) D)) (E (J 277 D) D)) D) (E (J 307 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 269 D) D)) D) (E (J 295 D) D)) (E (J 311 D) D)) D) (E (J 351 D) D)) (E (J 375 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 265 D) D)) D) D) D) D) D) D) (E (J 359 D) D)) D) (E (J 405 D) D)) (E (J 435 D) D)) D) (E (J 517 D) D)) (E (J 573 D) D)) D) (E (J 745 D) D)) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk732 : (State.search 40733 53088 89 3).Closed :=
  checkCertificate_sound cert_chunk732 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk733 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 40733 53088 89 3) chunk732) D) D) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 339 D) D)) D) D) D) D) D) D) (E (J 503 D) D)) D) (E (J 601 D) D)) (E (J 671 D) D)) D) (E (J 883 D) D)) (E (J 1061 D) D)) D) (E (J 1861 D) D)) D) D)) D)) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 387 D) D)) D) (E (J 425 D) D)) D) D) D) D) D) D) (E (J 723 D) D)) D) (E (J 945 D) D)) (E (J 1125 D) D)) D) (E (J 1889 D) D)) (E (J 2953 D) D)) D)) D)) D) D) (E (J 107 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 641 D) D)) D) (E (J 757 D) D)) D) D) D) D) D) D) (E (J 2829 D) D)) D) (E (J 31639 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk733 : (State.search 40733 53088 73 3).Closed :=
  checkCertificate_sound cert_chunk733 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk734 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P D (E (J 195 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P D (E (J 195 D) D)) (E (J 197 D) D)) D) D) D) D) (E (J 209 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 199 D) D)) D) (E (J 203 D) D)) (E (J 205 D) D)) D) D) D) D) (E (J 219 D) D)) (E (J 221 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 205 D) D)) (E (J 207 D) D)) D) (E (J 211 D) D)) (E (J 215 D) D)) D) D) D) D) (E (J 229 D) D)) (E (J 231 D) D)) D) D) (E (J 243 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 211 D) D)) (E (J 213 D) D)) D) (E (J 219 D) D)) (E (J 221 D) D)) D) D) D) D) (E (J 237 D) D)) (E (J 239 D) D)) D) D) (E (J 251 D) D)) D) D) (E (J 265 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk734 : (State.search 1463 1920 163 3).Closed :=
  checkCertificate_sound cert_chunk734 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk735 : Certificate := (P (P (P (P (P (P (S (State.search 1463 1920 163 3) chunk734) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 223 D) D)) (E (J 225 D) D)) D) (E (J 231 D) D)) (E (J 233 D) D)) D) D) D) D) (E (J 251 D) D)) (E (J 255 D) D)) D) D) (E (J 267 D) D)) D) D) (E (J 283 D) D)) D) (E (J 295 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 221 D) D)) D) D) D) D) D) (E (J 235 D) D)) (E (J 239 D) D)) D) (E (J 245 D) D)) (E (J 249 D) D)) D) D) D) D) (E (J 267 D) D)) (E (J 271 D) D)) D) D) (E (J 287 D) D)) D) D) (E (J 305 D) D)) D) (E (J 319 D) D)) D) D) (E (J 345 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk735 : (State.search 1463 1920 151 3).Closed :=
  checkCertificate_sound cert_chunk735 _ (by decide +kernel)

end OddValuation17
